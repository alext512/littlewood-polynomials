import Symmetry.Powers
import Obstruction.Obstruction

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The original integer-polynomial formulation, independently of
the Fourier construction. -/

open Obstruction

def Littlewood (n : ℕ) (P : ℤ[X]) : Prop :=
  P.natDegree+1 = n ∧ ∀ i < n, P.coeff i = 1 ∨ P.coeff i = -1
def AtLeast (P : ℤ[X]) (k : ℕ) : Prop := ((X:ℤ[X])-1)^k ∣ P
def Exactly (P : ℤ[X]) (k : ℕ) : Prop := AtLeast P k ∧ ¬ AtLeast P (k+1)
def Mirror (n k : ℕ) (P : ℤ[X]) : Prop :=
  ∀ i < n, P.coeff (n-1-i) = (-1:ℤ)^k * P.coeff i

variable {n k : ℕ} {u : Word} {P : ℤ[X]}

theorem order_succ_iff : Order n u (k+1) ↔ Order n u k ∧ moment n u k = 0 := by
  constructor
  · intro h
    exact ⟨h.weaken (by omega),h k (by omega)⟩
  · rintro ⟨h,a⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with p|rfl
    · exact h i p
    · exact a

theorem exact_divisibility : Exact n u k ↔ Exactly (polynomial n u) k := by
  simp only [Exact, Exactly,AtLeast,← divisibility, order_succ_iff]
  tauto

theorem to_polynomial (p : 0 < n) (h : Signs n u) : Littlewood n (polynomial n u) := by
  have E := polynomial_coeff n u (n-1) (by omega)
  have f : (polynomial n u).coeff (n-1) ≠ 0 := by
    rw [E]
    rcases h (n-1) (by omega) with a|a <;> simp [a]
  have z : polynomial n u ≠ 0 := by intro e; exact f (by rw [e,coeff_zero])
  have g := (natDegree_lt_iff_degree_lt z).mpr (deg_lt n u)
  have b := le_natDegree_of_ne_zero f
  refine ⟨by omega,?_⟩
  intro i hi
  rw [polynomial_coeff n u i hi]
  exact h i hi

theorem of_polynomial (h : Littlewood n P) :
    Signs n P.coeff ∧ polynomial n P.coeff = P := by
  refine ⟨h.2,?_⟩
  rw [Obstruction.polynomial,← h.1]
  exact (as_sum_range_C_mul_X_pow P).symm

theorem polynomial_failure {n k : ℕ}
    (p : 0 < n) (e : Precisely n k)
    (bound : ∀ j, Attainable n j → j ≤ k)
    (no : ¬ ∃ u, Signs n u ∧ Order n u k ∧ Reflected n k u) :
    (∃ P, Littlewood n P ∧ Exactly P k) ∧
    (∀ P, Littlewood n P → ∀ j, AtLeast P j → j ≤ k) ∧
    ¬ ∃ P, Littlewood n P ∧ AtLeast P k ∧ Mirror n k P := by
  obtain ⟨u,sig,ex⟩ := e
  refine ⟨⟨polynomial n u,to_polynomial p sig,exact_divisibility.mp ex⟩,?_,?_⟩
  · intro P l j q
    obtain ⟨sg,eq⟩ := of_polynomial l
    exact bound j ⟨_,sg,divisibility.mpr (by rw [eq]; exact q)⟩
  · rintro ⟨P,l,q,m⟩
    obtain ⟨sg,eq⟩ := of_polynomial l
    exact no ⟨_,sg,divisibility.mpr (by rw [eq]; exact q),m⟩

end

end Symmetry
