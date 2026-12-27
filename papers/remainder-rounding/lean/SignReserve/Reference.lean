import SignReserve.Recover
import Mathlib.Data.Fintype.Pi

namespace SignReserve
open Finset

/-- A finite reference implementation. The permutation sum is deliberately
independent of any efficient integer determinant routine. -/
def refDet : DetZ := fun ι _ _ A =>
  ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ:ℤ) * ∏ i, A (σ i) i

theorem refDet_exact : ExactDet refDet := by
  intro ι _ _ A
  exact (Matrix.det_apply' (Matrix.of A)).symm

variable {ι κ : Type}

def fixedRhs [DecidableEq ι] (y : κ → ℤ) (B S : Finset ι) (u : ι → Bool) : κ ⊕ ↥S → ℤ
  | .inl j => y j
  | .inr j => if j.val ∈ B then (if u j.val then 1 else -1) else 0

def testPoint [Fintype ι] [Fintype κ] [DecidableEq ι]
    (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (x : ι → ℚ) : Bool :=
  decide ((∀ i, i ∈ B → |x i| ≤ 1) ∧ (∀ j, ∑ i, x i * (A i j:ℚ) = (y j:ℚ)))

/-- Enumerate possible pinned coordinates and endpoint choices, accepting only
after checking the original equations over the rationals. This fallback may
use exponential time. The reduction can use any exact solver. -/
def refQuery : Query := fun ι _ _ _ _ _ B A y =>
  decide (∃ (S : Finset ι) (u : ι → Bool),
    testPoint B A y (recover refDet (lock A S) (fixedRhs y B S u)) = true)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] {B : Finset ι}
    {A : ι → κ → ℤ} {y : κ → ℤ} {x : ι → ℚ}

theorem testPoint_exact : testPoint B A y x = true ↔ Mixed B A y (fun i => (x i:ℝ)) := by
  rw [testPoint,decide_eq_true_iff]
  constructor
  · rintro ⟨le,eq⟩
    refine ⟨fun i hi => ?_,fun j => ?_⟩
    · change |(x i:ℝ)| ≤ 1
      exact_mod_cast le i hi
    · change ∑ i, (x i:ℝ) * (A i j:ℝ) = (y j:ℝ)
      exact_mod_cast eq j
  · intro h
    refine ⟨fun i hi => ?_,fun j => ?_⟩
    · have le : |(x i:ℝ)| ≤ 1 := h.1 i hi
      exact_mod_cast le
    · have eq : ∑ i, (x i:ℝ) * (A i j:ℝ) = (y j:ℝ) := h.2 j
      exact_mod_cast eq

theorem refQuery_exact : ExactQuery refQuery := by
  intro ι κ _ _ _ _ B A y
  rw [refQuery,decide_eq_true_iff]
  constructor
  · rintro ⟨S,u,valid⟩
    exact ⟨_,testPoint_exact.mp valid⟩
  · intro feas
    obtain ⟨f,h,ind⟩ := freeze feas
    let u (i : ι) := decide (0 ≤ f i)
    have matchRhs : fixedRhs y B (cold B f) u = frozen B (cold B f) f y := by
      funext j
      rcases j with j|j
      · rfl
      · simp only [fixedRhs,frozen,u,decide_eq_true_eq,near]
        split
        · split <;> split <;> first | rfl | linarith
        · rfl
    refine ⟨cold B f,u,testPoint_exact.mpr ?_⟩
    rw [matchRhs,funext (recover_exact refDet_exact ind (locked h))]
    exact h

end SignReserve
