import XII.GridData

/-! Grid spacing has logarithm o(r²), uniformly with the fixed bases held outside the limit. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k : ℕ} {a b : ℝ}

theorem eventually_log_small (a : ℝ) (hb : 0 < b) (j : ℕ) :
    ∀ᶠ r : ℕ in atTop, a * Real.log (r:ℝ)^j ≤ b*r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (log_power_small (a/b) j)] with r h
  rwa [div_mul_eq_mul_div,div_le_iff₀ hb,mul_comm (r:ℝ)] at h

theorem Family.base_log (h : Family P Q) : 1/2 ≤ Real.log Q.minFac := by
  have he : (2:ℝ) ≤ Q.minFac := by exact_mod_cast h.right_prime.two_le
  linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) he,Real.log_two_gt_d9]

theorem floor_log (Q r : ℕ) :
    Real.log (floorLength Q r) = (r:ℝ)^2 * Real.log Q.minFac := by
  rw [floorLength,Nat.cast_pow,Real.log_pow,Nat.cast_pow]

theorem extra_le (hk : 0 < k) : (extraPower k:ℝ) ≤ 40 * level k := by
  have hd := dyadic_lt (show 2 ≤ 2*k by omega)
  have he : (2:ℝ)^Nat.clog 2 (2*k) ≤ (2*(2*(k:ℝ))) := by exact_mod_cast hd.le
  have hl := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)] at hl
  have hl' : Real.log 2 ≤ level k := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ 2*k by omega))
  unfold extraPower
  push_cast
  unfold level at *
  linarith only [hl,hl',mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
    (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 (2*k)))]

theorem Family.level_le (h : Family P Q) (hr : 3*Q.totient ≤ r) :
    level (demand Q r) ≤ 4 * Real.log r := by
  have hp := h.phi_two
  have hk : 0 < demand Q r := (pow_pos (by omega : 0 < r) 3).trans_le (h.k_lower r)
  have he : 2 * (demand Q r:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast h.k_upper hr
  have hm := Real.log_le_log (by positivity) he
  rwa [Real.log_pow,Nat.cast_ofNat] at hm

theorem common_log (hr : 0 < r) :
    Real.log (commonMultiple (horizon r)) ≤ horizon r * (3 * Real.log r) := by
  have hh := hr.trans_le (horizon_ge r)
  have he : (commonMultiple (horizon r):ℝ) ≤ (horizon r:ℝ)^horizon r := by
    exact_mod_cast common_le (horizon r)
  have hl := Real.log_le_log (by exact_mod_cast common_pos (horizon r)) he
  rw [Real.log_pow] at hl
  have hu : (horizon r:ℝ) ≤ (r:ℝ)^3 := by exact_mod_cast Nat.sqrt_le_self (r^3)
  have hv := Real.log_le_log (by positivity) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hv
  exact hl.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _))

theorem Family.spacing_log (h : Family P Q) (hr : 3*Q.totient ≤ r) :
    Real.log (spacing P Q r) ≤ horizon r * (3*Real.log r) +
      (160*Real.log (wheel P Q))*Real.log r := by
  have hp := h.phi_two
  have hr' : 0 < r := by omega
  have hk := (pow_pos hr' 3).trans_le (h.k_lower r)
  have hw := wheel_pos P Q
  have hl := common_pos (horizon r)
  rw [spacing,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  apply add_le_add (common_log hr')
  have he := (extra_le hk).trans (mul_le_mul_of_nonneg_left (h.level_le hr) (by norm_num))
  exact (mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg _)).trans_eq (by ring)

theorem Family.spacing_small (h : Family P Q) (hb : 0 < b) :
    ∀ᶠ r : ℕ in atTop, Real.log (spacing P Q r) ≤ b*(r:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop (3*Q.totient),eventually_log_small 9
    (by positivity : 0 < (b/2)^2) 2,
    eventually_log_small (160 * Real.log (wheel P Q)) (half_pos hb) 1] with r hr hs ht
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (by have := h.phi_two; omega : 1 ≤ r)
  have he : (horizon r:ℝ)^2 ≤ (r:ℝ)^3 := by exact_mod_cast (horizon_spec r).1
  have hu : horizon r * (3*Real.log r) ≤ b/2*(r:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,show (3:ℝ)^2=9 by norm_num]
    calc _
        ≤ (r:ℝ)^3*((b/2)^2*r) := mul_le_mul he hs (by positivity) (by positivity)
      _ = _ := by ring
  rw [pow_one] at ht
  have hv : b/2*r ≤ b/2*(r:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hr1) (by positivity)
  exact (h.spacing_log hr).trans ((add_le_add hu (ht.trans hv)).trans_eq (by ring))

end
end XII
