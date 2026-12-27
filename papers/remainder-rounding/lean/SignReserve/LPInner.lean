import SignReserve.Recover
import SignReserve.Oracle

namespace SignReserve
open Finset

def innerKeys (d m : ℕ) : List (Stencil d m ⊕ Fin m) :=
  (((none :: (List.finRange (d+1)).map some) ×ˢ List.finRange m).map Sum.inl) ++
    ((List.finRange m).map Sum.inr)

theorem inner_all (d m : ℕ) (i : Stencil d m ⊕ Fin m) : i ∈ innerKeys d m := by
  rcases i with ⟨i,j⟩|j
  · cases i <;> simp [innerKeys]
  · simp [innerKeys]

theorem inner_size (d m : ℕ) : (innerKeys d m).length = loss d m + m := by
  simp [innerKeys,List.length_product,loss]
  ring

def innerSolver (Q : Query) (D : DetZ) (d m : ℕ) : FloorFn m (Stencil d m) :=
  fun A y b i =>
    ⌊solve Q D (boundedRows _ m) (augmented A b) y (innerKeys d m) (.inl i)⌋

variable {Q : Query} {D : DetZ}

/-- The interval program is augmented by one bounded variable per equation.
The same solver handles unrestricted coefficients and the additional box. -/
theorem inner_exact (q : ExactQuery Q) (cd : ExactDet D) (d m : ℕ) :
    ShortFloor (innerSolver Q D d m) := by
  intro A y b feas
  obtain ⟨ok,_,sm⟩ := solve_spec q cd (inner_all d m) (strip_augment feas)
  refine ⟨_,strip_project ok,?_,fun k a h c => ?_⟩
  · intro i
    exact (Rat.floor_cast _).symm
  have cap (i : Stencil d m ⊕ Fin m) (j) : |augmented A b i j| ≤ 2^k := by
    cases i with
    | inl i => exact a i j
    | inr i =>
      simp only [augmented]
      split
      · rwa [abs_of_nonneg (Int.natCast_nonneg b)]
      · rw [abs_zero]; positivity
  have t := (sm k cap h).reindex Sum.inl
  rw [Fintype.card_sum,Fintype.card_fin] at t
  exact t

end SignReserve
