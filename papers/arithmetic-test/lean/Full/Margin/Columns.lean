import Margin.Grid

noncomputable section

open Finset

namespace Margin

/-- Only indices 0 through degree are used. The declared degree is a cap. -/
structure Column where
  phase : ℂ
  unit : ‖phase‖ = 1
  degree : ℕ
  coeff : ℕ → ℂ

def Column.eval (p : Column) (x : ℂ) : ℂ :=
  ∑ r ∈ range (p.degree+1), p.coeff r * x^r

def Column.tail (p : Column) (x : ℂ) : ℂ :=
  ∑ r ∈ range p.degree, p.coeff (r+1) * x^r

theorem Column.split (p : Column) (x : ℂ) :
    p.eval x = p.coeff 0 + x * p.tail x := by
  rw [Column.eval, sum_range_succ', add_comm, pow_zero, mul_one, Column.tail, mul_sum]
  congr 1
  exact sum_congr rfl fun r _ => by rw [pow_succ]; ring

theorem Column.at_zero (p : Column) : p.eval 0 = p.coeff 0 := by
  rw [p.split, zero_mul, add_zero]

theorem Column.quotient (p : Column) (x : ℂ) (hx : x ≠ 0) :
    (p.eval x - p.eval 0) / x = p.tail x := by
  rw [p.at_zero, p.split, add_sub_cancel_left, mul_div_cancel_left₀ _ hx]

/-- The moment input is at the original, untranslated integer indices. -/
def Lower (n : ℕ) (u : ℕ → ℝ) (p : Column) : Prop :=
  ∀ r < p.degree, (∑ j ∈ range n, (u j : ℂ) * p.phase^j * (j : ℂ)^r) = 0

variable {ι : Type*} [Fintype ι]

/-- Representation (36), with real values on the entire longer grid. -/
def Represents (N : ℕ) (P : ι → Column) (h : ℕ → ℝ) : Prop :=
  ∀ j < N, (h j : ℂ) = ∑ i, (P i).phase^j * (P i).eval (node N j)

def constants (P : ι → Column) : ℝ := ∑ i, ‖(P i).eval 0‖

def frozen (P : ι → Column) (j : ℕ) : ℂ :=
  ∑ i, (P i).phase^j * (P i).eval 0

theorem constants_nonneg (P : ι → Column) : 0 ≤ constants P :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem frozen_le (P : ι → Column) (j : ℕ) : ‖frozen P j‖ ≤ constants P := by
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [norm_mul, norm_pow, (P i).unit, one_pow, one_mul]

end Margin
