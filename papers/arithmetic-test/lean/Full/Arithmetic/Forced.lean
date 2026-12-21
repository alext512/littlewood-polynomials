import Arithmetic.Short

/-! The strict compulsory odd divisors at the top threshold. -/
namespace Arithmetic
open Filter Finset Polynomial
open scoped Topology Classical
noncomputable section

def topRatio (m : ℕ) := Real.log (2*(block m:ℝ)) / scale m

def forced (m k : ℕ) := over m k (topRatio m)

variable {m k n p : ℕ} {a x : ℝ} {M K : ℕ → ℕ} {V G : ℤ[X]} {r : Bool}

theorem topRatio_eq (hm : 0 < m) : topRatio m = 1 + Real.log 2 / scale m := by
  have h := block_pos m
  rw [topRatio,Real.log_mul (by norm_num) (by positivity),add_div]
  change Real.log 2 / scale m + scale m / scale m = _
  rw [div_self (scale_pos hm).ne',add_comm]

theorem topRatio_le (hm : 0 < m) : 1 ≤ topRatio m := by
  rw [topRatio_eq hm]
  exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by norm_num)) (scale_pos hm).le)

theorem topRatio_limit : Tendsto topRatio atTop (𝓝 1) := by
  have h := (scale_atTop.const_div_atTop (Real.log 2)).const_add 1
  rw [add_zero] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hm => (topRatio_eq hm).symm)

theorem over_prime (hm : Broad m) (hk : k ≤ cap m) (a : ℝ) :
    ∀ p ∈ over m k a, Nat.Prime p := fun _ hp =>
  hm.large_prime hk (mem_over.mp hp).1 (mem_over.mp hp).2.1

theorem over_short (m k : ℕ) {b : ℝ} (h : a ≤ b) : over m k b ⊆ short m k a :=
  fun _ hp => mem_short.mpr ⟨(mem_over.mp hp).1,.inr (h.trans (mem_over.mp hp).2.2.le)⟩

theorem Parity.forced (h : Parity n (orderPoly m k) V G) (hm : Broad m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (hp : p ∈ Arithmetic.forced m k) : p ∣ n := by
  obtain ⟨hp,hl,hr⟩ := mem_over.mp hp
  have hh := hm.room.order_le hk
  have := hm.room.1
  have hm' : 0 < m := by omega
  have he := hm.lone hk (Subset.refl _) hp hl
  exact h.required_divisor hm' hk0 (by omega) (powers_primePow hp) he.odd
    ((div_lt_div_iff_of_pos_right (scale_pos hm')).mp hr)

theorem Outer.forced_dvd (h : Outer m n k r) (hm : Broad m) :
    primeProduct (forced m k) ∣ n := by
  obtain ⟨_,hk0,hk,h⟩ := h
  exact primeProduct_dvd (over_prime hm hk _) (fun _ hp => h.1.1.forced hm hk0 hk hp)

theorem Regime.forced_limit (h : Regime M K x) :
    Tendsto (fun i => mass (forced (M i) (K i))/scale (M i)) atTop (𝓝 x) := by
  simpa only [div_one] using h.over_limit (topRatio_limit.comp h.blocks) (by norm_num)

theorem product_limit {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ i in atTop, ∀ p ∈ S i, Nat.Prime p)
    (hl : Tendsto (fun i => mass (S i)/scale (M i)) atTop (𝓝 a)) :
    Tendsto (fun i => Real.log (primeProduct (S i):ℝ)/scale (M i)) atTop (𝓝 a) := by
  apply hl.congr'
  filter_upwards [hs] with i hi
  rw [primeProduct_log hi]

end
end Arithmetic
