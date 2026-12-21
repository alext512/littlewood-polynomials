import Arithmetic.Enumeration

/-! Concrete words with exact moments, independently checked in Lean.
Each list gives the zero-based positions having positive sign. -/
namespace Arithmetic.Examples
open Finset Polynomial
noncomputable section

def eight : Bits 8 := fun i => [0,3,5,6].contains i.val
def twelve : Bits 12 := fun i => [0,2,6,7,8,10].contains i.val
def fortyEight : Bits 48 := fun i =>
  [0,1,6,9,10,11,12,13,15,16,20,21,26,27,31,32,34,35,36,37,38,41,46,47].contains i.val

def calcMoment (u : Obstruction.Word) (t : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => calcMoment u t n + u n*(n:ℤ)^t

theorem moment_eq (u : Obstruction.Word) (n t : ℕ) :
    Obstruction.moment n u t = calcMoment u t n := by
  unfold Obstruction.moment
  induction n with
  | zero => simp [calcMoment]
  | succ n ih => rw [Finset.sum_range_succ,ih,calcMoment]

theorem exact_of_check {n k : ℕ} (f : Bits n)
    (h : ∀ t : Fin k, calcMoment (signs f) t n = 0)
    (hg : calcMoment (signs f) k n ≠ 0) : Obstruction.Exact n (signs f) k :=
  ⟨fun t ht => (moment_eq _ _ _).trans (h ⟨t,ht⟩),by rwa [moment_eq]⟩

theorem mirror_of_check {n k : ℕ} (f : Bits n)
    (h : ∀ j : Fin n, signs f (n-1-j) = (-1:ℤ)^k * signs f j) : Mirror n k (signs f) :=
  fun j hj => h ⟨j,hj⟩

theorem order_eight : Obstruction.Exact 8 (signs eight) 3 ∧ Mirror 8 3 (signs eight) :=
  ⟨exact_of_check eight (by decide) (by decide),mirror_of_check eight (by decide)⟩

theorem product_eight :
    Obstruction.polynomial 8 (signs eight) = (1-X)*(1-X^2)*(1-X^4) := by
  norm_num [Obstruction.polynomial,Finset.sum_range_succ,
    show signs eight 0 = 1 by decide,
    show signs eight 1 = -1 by decide,
    show signs eight 2 = -1 by decide,
    show signs eight 3 = 1 by decide,
    show signs eight 4 = -1 by decide,
    show signs eight 5 = 1 by decide,
    show signs eight 6 = 1 by decide,
    show signs eight 7 = -1 by decide]
  ring

theorem order_twelve : Obstruction.Exact 12 (signs twelve) 3 ∧ Mirror 12 3 (signs twelve) :=
  ⟨exact_of_check twelve (by decide) (by decide),mirror_of_check twelve (by decide)⟩

theorem third_twelve : Obstruction.moment 12 (signs twelve) 3 = -198 := by
  rw [moment_eq]
  decide

theorem alternating_twelve : (Obstruction.polynomial 12 (signs twelve)).eval (-1) = 8 := by
  norm_num [Obstruction.polynomial,Finset.sum_range_succ,
    show signs twelve 0 = 1 by decide,
    show signs twelve 1 = -1 by decide,
    show signs twelve 2 = 1 by decide,
    show signs twelve 3 = -1 by decide,
    show signs twelve 4 = -1 by decide,
    show signs twelve 5 = -1 by decide,
    show signs twelve 6 = 1 by decide,
    show signs twelve 7 = 1 by decide,
    show signs twelve 8 = 1 by decide,
    show signs twelve 9 = -1 by decide,
    show signs twelve 10 = 1 by decide,
    show signs twelve 11 = -1 by decide]

theorem order_fortyEight :
    Obstruction.Exact 48 (signs fortyEight) 6 ∧ Mirror 48 6 (signs fortyEight) :=
  ⟨exact_of_check fortyEight (by decide) (by decide),mirror_of_check fortyEight (by decide)⟩

theorem sixth_fortyEight : Obstruction.moment 48 (signs fortyEight) 6 = 94625280 := by
  rw [moment_eq]
  decide

end
end Arithmetic.Examples
