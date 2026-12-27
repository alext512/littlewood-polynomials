import Biased.Model

namespace Biased
open Finset

/-! Control of the product after extracting a real factor in each row. -/

noncomputable section

theorem unit_distance {ι : Type} (z : ι → ℂ) (s : Finset ι)
    (h : ∑ j ∈ s, ‖z j‖ ≤ (1:ℝ)/4) :
    ‖(∏ j ∈ s, (1 + z j)) - 1‖ ≤ 2 * ∑ j ∈ s, ‖z j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    rw [prod_insert hi,sum_insert hi]
    have b : ∑ j ∈ s, ‖z j‖ ≤ (1:ℝ)/4 := by linarith [norm_nonneg (z i)]
    have t := ih b
    let P := ∏ j ∈ s, (1 + z j)
    have p : ‖P‖ ≤ 2 := by
      calc
        ‖P‖ = ‖(P-1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖P-1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_one]; change ‖P-1‖ ≤ _ at t; linarith
    change ‖(1+z i)*P-1‖ ≤ _
    rw [show (1+z i)*P-1 = z i * P + (P-1) by ring]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,mul_add 2,mul_comm 2 ‖z i‖]
    exact add_le_add (mul_le_mul_of_nonneg_left p (norm_nonneg _)) t

theorem unit_real {ι : Type} [Fintype ι] (z : ι → ℂ)
    (h : ∑ j, ‖z j‖ ≤ (1:ℝ)/4) :
    1/2 ≤ (∏ j, (1 + z j)).re := by
  have b := (Complex.abs_re_le_norm _).trans (unit_distance z univ h)
  rw [Complex.sub_re,Complex.one_re] at b
  linarith [(abs_le.mp b).1]

end

end Biased
