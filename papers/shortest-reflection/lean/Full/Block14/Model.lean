import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset
namespace Block14

/-- Only indices strictly below 31 are read. -/
abbrev Word := ℕ → ℤ

/-- The extra 31 avoids truncated subtraction for w ≥ 1 and i < 31. -/
def mate (w i : ℕ) := (w+30-i)%31

def Reflects (w : ℕ) (σ : ℤ) (z : Word) : Prop :=
  ∀ i < 31, z (mate w i) = σ * z i

def Position (w C i : ℕ) (x : ℤ) :=
  |x| ≤ (C : ℤ) ∧ x % 2 = if i < w then 1 else 0

def moment (b : ℕ) (z : Word) : ℤ :=
  ∑ i ∈ range 31, (i.choose b : ℤ) * z i

def Modular (w C : ℕ) (z : Word) :=
  (∀ i < 31, Position w C i (z i)) ∧ ∀ b < 14, (31 : ℤ) ∣ moment b z

def Pass (w C : ℕ) (z : Word) :=
  Modular w C z ∧ ∑ i ∈ range 31, z i = 0

def EitherSign (w : ℕ) (z : Word) :=
  Reflects w 1 z ∨ Reflects w (-1) z

theorem mate_lt (w i : ℕ) : mate w i < 31 :=
  Nat.mod_lt _ (by decide)

theorem mate_twice {w i : ℕ} (hw : w ≤ 31) (hi : i < 31) :
    mate w (mate w i) = i := by
  unfold mate
  omega

theorem mate_congr {w i : ℕ} (hw : 0 < w) (hi : i < 31) :
    (mate w i : ℤ) = ((w : ℤ)-1-i)%31 := by
  unfold mate
  omega

/-- A simple bounded evaluator for the finite arithmetic. -/
def tot (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => tot f n + f n

theorem tot_eq (f : ℕ → ℤ) (n : ℕ) : tot f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [tot, ih, sum_range_succ]

def bin (i b : ℕ) : ℕ :=
  if b ≤ i then i.factorial / (b.factorial * (i-b).factorial) else 0

theorem bin_eq (i b : ℕ) : bin i b = i.choose b := by
  unfold bin
  split
  · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def every (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every P n && P n

theorem every_eq {P : ℕ → Bool} {n : ℕ} (h : every P n = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact h.2
    · exact ih h.1 i e

end Block14
