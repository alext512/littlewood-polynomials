import Biased.Average

namespace Biased
open Finset

/-! Combining the exact average with the pointwise lower estimates. -/

noncomputable section
variable {m k L : ℕ}

theorem strengthened {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 0 < L) (h : Test A w g) :
    ((L:ℝ)^k)⁻¹ - ((L:ℝ)^k)⁻¹^2 + ((L:ℝ)^k)⁻¹^3 ≤ probability A w := by
  have b := total hl h
  rw [inversion_real hl h.lengths] at b
  have hp : (0:ℝ) < (L:ℝ)^k := by positivity
  apply le_of_mul_le_mul_right _ hp
  refine le_trans (le_of_eq ?_) b
  generalize (L:ℝ)^k = x at *
  field_simp
  ring

theorem lower {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 0 < L) (h : Test A w g) :
    ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ ≤ probability A w := by
  rw [Nat.mul_comm 2 k,pow_mul,← inv_pow ((L:ℝ)^k) 2]
  refine le_trans ?_ (strengthened hl h)
  exact le_add_of_nonneg_right (by positivity)

theorem at_least_two (hl : 2 ≤ L) (hk : 0 < k) : (2:ℝ) ≤ (L:ℝ)^k := by
  have e : (2:ℝ) ≤ L := by exact_mod_cast hl
  have d : 1 ≤ (L:ℝ) := by linarith
  exact e.trans (le_self_pow₀ d (Nat.ne_of_gt hk))

theorem half (hl : 2 ≤ L) (hk : 0 < k) :
    1/2 * ((L:ℝ)^k)⁻¹ ≤ ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ := by
  rw [Nat.mul_comm 2 k,pow_mul,← inv_pow ((L:ℝ)^k) 2]
  have h := at_least_two hl hk
  generalize (L:ℝ)^k = x at *
  have hp : 0 < x := by linarith
  have b : x⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  nlinarith [mul_le_mul_of_nonneg_right b (inv_nonneg.mpr hp.le)]

end

end Biased
