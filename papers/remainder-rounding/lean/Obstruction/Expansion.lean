import Obstruction.Moments
import Mathlib.Algebra.Polynomial.Div

namespace Obstruction
open Finset

/-! Substitution turns the order hypothesis into a divisibility
statement in the integer polynomial ring. -/

open Polynomial
noncomputable section

def polynomial (n : ℕ) (u : Word) : ℤ[X] := ∑ j ∈ range n, C (u j) * X^j
def D : ℤ[X] := X - 1
def expandAtOne : ℤ[X] →+* ℤ[X] := compRingHom (X + 1)

variable {n k t : ℕ} {u : Word}

theorem expand_D : expandAtOne D = X := by
  simp [expandAtOne,D]

theorem expand_column (n : ℕ) (u : Word) (t : ℕ) :
    (expandAtOne (polynomial n u)).coeff t = column n u t := by
  rw [polynomial, map_sum, finset_sum_coeff, column]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_pow, show expandAtOne X = X + 1 by simp [expandAtOne],
    show expandAtOne (C (u j)) = C (u j) by simp [expandAtOne],
    coeff_C_mul, coeff_X_add_one_pow]

theorem undo (f : ℤ[X]) : compRingHom D (expandAtOne f) = f := by
  change (f.comp (X + 1)).comp (X - 1) = f
  rw [comp_assoc]
  simp

theorem Order.dvd (o : Order n u k) : D^k ∣ polynomial n u := by
  have h : X^k ∣ expandAtOne (polynomial n u) := by
    apply X_pow_dvd_iff.mpr
    intro t ht
    rw [expand_column]
    exact o.column_zero ht
  obtain ⟨q,hq⟩ := h
  have e := congrArg (compRingHom D) hq
  rw [undo, map_mul, map_pow, show compRingHom D X = D by simp] at e
  exact ⟨_,e⟩

theorem polynomial_coeff (n : ℕ) (u : Word) (i : ℕ) (hi : i < n) :
    (polynomial n u).coeff i = u i := by
  rw [polynomial, finset_sum_coeff, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ ne
    simp [coeff_X_pow,ne,ne.symm]

end

end Obstruction
