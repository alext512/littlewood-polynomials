import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Biased
open Finset

/-! A mass on the entire finite cube, exact signed column sums,
and a separate integral shift at each row and frequency. -/

noncomputable section

abbrev Table (m k : ℕ) := Fin m → Fin k → ℤ
abbrev Bias (m : ℕ) := Fin m → ℝ
abbrev Sample (m : ℕ) := Fin m → Bool
abbrev Mode (k L : ℕ) := Fin k → Fin L
abbrev Rounding (m k L : ℕ) := Mode k L → Fin m → ℤ

variable {m k L : ℕ}

def sign (b : Bool) : ℤ := if b then 1 else -1
def tilt (w : ℝ) (b : Bool) := (1 + sign b * w) / 2
def variance (w : ℝ) := 1 - w^2

def weight (w : Bias m) (s : Sample m) := ∏ j, tilt (w j) (s j)
def output (A : Table m k) (s : Sample m) (t : Fin k) := ∑ j, sign (s j) * A j t
def ZeroEvent (A : Table m k) (s : Sample m) : Prop := ∀ t, output A s t = 0

instance (A : Table m k) (s : Sample m) : Decidable (ZeroEvent A s) := by
  unfold ZeroEvent
  infer_instance

def probability (A : Table m k) (w : Bias m) :=
  ∑ s : Sample m, if ZeroEvent A s then weight w s else 0

def bounded (w : Bias m) : Prop := ∀ j, |w j| ≤ 1
def budget (A : Table m k) (L : ℕ) : Prop := ∀ t, ∑ j, |A j t| < (L:ℤ)

def phaseRow (A : Table m k) (a : Mode k L) (j : Fin m) :=
  (2 / (L:ℝ)) * ∑ t, (a t).val * (A j t : ℝ)
def residual (A : Table m k) (g : Rounding m k L) (a : Mode k L) : Bias m :=
  fun j => phaseRow A a j + (g a j : ℝ)
def energy (w u : Bias m) := ∑ j, variance (w j) * (u j)^2
def cubic (w u : Bias m) := ∑ j, variance (w j) * |w j| * |u j|^3

structure Tested (w u : Bias m) (g : Fin m → ℤ) : Prop where
  square : ∀ j, variance (w j) * (u j)^2 ≤ 1/32
  cube : cubic w u ≤ 1/512
  even : ∃ z : ℤ, (∑ j, w j * u j) - ∑ j, (g j : ℝ) = 2 * z

structure Test (A : Table m k) (w : Bias m) (g : Rounding m k L) : Prop where
  lengths : budget A L
  means : bounded w
  nearest : ∀ a j, |residual A g a j| ≤ 1/2
  inside : ∀ a, energy w (residual A g a) ≤ k * Real.log L →
    Tested w (residual A g a) (g a)

theorem var_nonneg {w : ℝ} (h : |w| ≤ 1) : 0 ≤ variance w := by
  obtain ⟨a,b⟩ := abs_le.mp h
  unfold variance
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1-w) (by linarith : 0 ≤ 1+w)]

theorem output_lt {A : Table m k} (h : budget A L) (s : Sample m) (t : Fin k) :
    |output A s t| < (L:ℤ) := by
  unfold output
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_eq_of_lt ?_ (h t))
  apply sum_congr rfl
  intro j _
  rw [abs_mul]
  cases s j <;> simp [sign]

end

end Biased
