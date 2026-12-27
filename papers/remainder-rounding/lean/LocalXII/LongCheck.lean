import LocalXII.AllTrials
import LocalXII.ModLiteral

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

namespace Tracks
open scoped Classical
variable {F : Finset ℕ} {n a t i N : ℕ} {p j k : ℤ} {z : ℤ → ℤ}

attribute [local irreducible] Finset.univ

theorem trial_size : Nat.Prime 13 ∧ 11 < 13 ∧ 13 ≤ 2*11 ∧
    16*11^2*(J 11 13 height + 1) ≤ height := by
  refine ⟨by decide,by decide,by decide,?_⟩
  have sm : Nat.log 2 height < 114 :=
    Nat.log_lt_of_lt_pow (by decide : height ≠ 0) (by decide)
  unfold J
  exact le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (show 1+Nat.log 2 height ≤ 114 by omega)) 1)) (by decide)

/-- Greedy induction adds at the head, so the first pass processes the
last member. Nested loops run in increasing order of power, track and copy. -/
def visit : List Batch :=
  (((List.finRange 31) ×ˢ List.finRange 3) ×ˢ List.finRange 42).reverse

theorem visit_ok : visit.Nodup ∧ ∀ i, i ∈ visit := by
  refine ⟨List.nodup_reverse.mpr (((List.nodup_finRange 31).product (List.nodup_finRange 3)).product
    (List.nodup_finRange 42)),?_⟩
  rintro ⟨⟨a,b⟩,c⟩
  simp only [visit,List.mem_reverse,List.mem_product,List.mem_finRange,and_self]

/-- Joint finite result, with a single greedy placement before all challenges. -/
theorem long_check :
    Module.finrank Modular.F (Submodule.span Modular.F Modular.raw) = 141 ∧
    ∃ P r, Greedy visit P r ∧ ∃ p : Layout P, (reserve P).card = 171864 ∧
    ∀ t < 48,
      let w := word P (hits p t)
      Obstruction.Signs height w ∧
      (∑ j ∈ range height, w j) = 0 ∧
      (∑ j ∈ range height, w j * (j:ℤ)) = 0 ∧
      (∑ j ∈ range height, w j * (-1:ℤ)^(j%2)) = 0 ∧
      (∑ j ∈ range height, w j * (j.choose 2:ℤ)) ≠ 0 :=
  ⟨Modular.rank_test.2.1,all_trials visit visit_ok.1 visit_ok.2⟩

end Tracks

end Demo

end
end LocalXII
