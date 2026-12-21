import Arithmetic.SmallCost

/-! Compare the cutoff for the prime score with a fixed multiple of M.
The entire comparison is uniform along arbitrary convergent sequences
of orders and thresholds. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

def primeCurve (m k : ℕ) (y : ℝ) := (k:ℝ) * (Real.log y/(y-1)) / scale m

variable {m k p : ℕ} {u v a c x : ℝ}

theorem log_slope (hu : 1 < u) (hv : u ≤ v) :
    Real.log v / (v-1) ≤ Real.log u / (u-1) := by
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le hv
  have he := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  rw [Real.log_div hv0.ne' hu0.ne',le_sub_iff_add_le,le_div_iff₀ hu0] at he
  have hf := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  rw [Real.log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ hu0] at hf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  apply le_of_mul_le_mul_left _ hu0
  linarith only [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ u-1),
    mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ v-u)]

theorem primeCurve_anti (hm : 0 < m) (k : ℕ) (hu : 1 < u) (hv : u ≤ v) :
    primeCurve m k v ≤ primeCurve m k u :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_slope hu hv)
    (Nat.cast_nonneg _)) (scale_pos hm).le

theorem ratio_prime (m k : ℕ) (hp : p.Prime) : ratio m k p = primeCurve m k p := by
  rw [ratio,score,hp.minFac_eq,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,
    primeCurve,mul_div_assoc]

theorem ratio_anti (hm : 0 < m) (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ≤ q) : ratio m k q ≤ ratio m k p := by
  rw [ratio_prime m k hp,ratio_prime m k hq]
  exact primeCurve_anti hm k (by exact_mod_cast hp.one_lt) (by exact_mod_cast h)

theorem primeCurve_scale (hm : 1 < scale m) (k : ℕ) (hc : 0 < c) :
    primeCurve m k (c * scale m) =
      intensity m k * (1 + Real.log c * (Real.log (scale m))⁻¹) / (c - (scale m)⁻¹) := by
  have hs : 0 < scale m := by linarith
  have hl := Real.log_pos hm
  rw [primeCurve,Real.log_mul hc.ne' hs.ne',intensity,
    show c - (scale m)⁻¹ = (c * scale m - 1)/scale m by field_simp]
  rw [div_div_eq_mul_div,← mul_div_assoc,div_right_comm]
  congr 1
  field_simp
  ring

variable {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem curve_limit (hm : Tendsto M atTop atTop)
    (hx : Tendsto (fun i => intensity (M i) (K i)) atTop (𝓝 x)) (hc : 0 < c) :
    Tendsto (fun i => primeCurve (M i) (K i) (c * scale (M i))) atTop (𝓝 (x/c)) := by
  have hs := scale_atTop.comp hm
  have hl := (log_scale_atTop.comp hm).inv_tendsto_atTop.const_mul (Real.log c)
  have he := (hx.mul (hl.const_add 1)).div (hs.inv_tendsto_atTop.const_sub c)
    (by simpa using hc.ne' : c - 0 ≠ 0)
  simp only [mul_zero,add_zero,mul_one,sub_zero] at he
  apply he.congr'
  filter_upwards [hs.eventually_gt_atTop 1] with i hi
  exact (primeCurve_scale hi _ hc).symm

theorem curve_lower (hm : Tendsto M atTop atTop)
    (hx : Tendsto (fun i => intensity (M i) (K i)) atTop (𝓝 x))
    (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a) (hc : 0 < c) (h : c < x/a) :
    ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → (p:ℝ) ≤ c*scale (M i) → A i < ratio (M i) (K i) p := by
  have hh : a < x/c := (lt_div_iff₀ hc).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ha0).mp h)
  filter_upwards [hm.eventually_gt_atTop 0,ha.eventually_lt (curve_limit hm hx hc) hh]
    with i hi he
  intro p hp hp'
  rw [ratio_prime _ _ hp]
  exact he.trans_le (primeCurve_anti hi _ (by exact_mod_cast hp.one_lt) hp')

theorem curve_upper (hm : Tendsto M atTop atTop)
    (hx : Tendsto (fun i => intensity (M i) (K i)) atTop (𝓝 x))
    (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a) (hc : 0 < c) (h : x/a < c) :
    ∀ᶠ i in atTop, ∀ p : ℕ, p.Prime → A i ≤ ratio (M i) (K i) p → (p:ℝ) < c*scale (M i) := by
  have hh : x/c < a := (div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ha0).mp h)
  filter_upwards [hm.eventually_gt_atTop 0,(curve_limit hm hx hc).eventually_lt ha hh,
    ((scale_atTop.comp hm).const_mul_atTop hc).eventually_gt_atTop 1] with i hi he h1
  intro p hp hp'
  rw [ratio_prime _ _ hp] at hp'
  exact lt_of_not_ge fun hge => (not_lt_of_ge hp') ((primeCurve_anti hi _ h1 hge).trans_lt he)

end
end Arithmetic
