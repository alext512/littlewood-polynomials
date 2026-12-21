import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Obstruction
open Finset

/-! The order convention and its binomial consequence. -/

abbrev Word := ℕ → ℤ

def Signs (n : ℕ) (u : Word) : Prop := ∀ j < n, u j = 1 ∨ u j = -1
def moment (n : ℕ) (u : Word) (t : ℕ) : ℤ := ∑ j ∈ range n, u j * (j:ℤ)^t
def Order (n : ℕ) (u : Word) (k : ℕ) : Prop := ∀ t < k, moment n u t = 0
def Exact (n : ℕ) (u : Word) (k : ℕ) : Prop := Order n u k ∧ moment n u k ≠ 0
def Symmetric (n : ℕ) (u : Word) : Prop := ∀ j < n, u (n-1-j) = u j
def column (n : ℕ) (u : Word) (t : ℕ) : ℤ := ∑ j ∈ range n, u j * (j.choose t : ℤ)

variable {n k h t : ℕ} {u : Word}

theorem Order.weaken (o : Order n u k) (le : h ≤ k) : Order n u h :=
  fun i hi => o i (hi.trans_le le)

theorem Order.balance (o : Order n u k) (hk : 0 < k) : ∑ j ∈ range n, u j = 0 := by
  simpa [moment] using o 0 hk

theorem falling (j t : ℕ) :
    (j.choose (t+1) : ℤ) * ((t:ℤ)+1) = j.choose t * ((j:ℤ) - t) := by
  rcases le_or_gt t j with h|h
  · have eq := congrArg (fun x : ℕ => (x : ℤ)) (Nat.choose_succ_right_eq j t)
    simpa [Nat.cast_sub h] using eq
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j < t+1)]
    simp

theorem Order.mixed (o : Order n u k) (a : h + t < k) :
    ∑ j ∈ range n, u j * (j:ℤ)^h * (j.choose t : ℤ) = 0 := by
  induction t generalizing h with
  | zero => simpa [moment] using o h a
  | succ t ih =>
    have e : (∑ j ∈ range n, u j * (j:ℤ)^h * (j.choose (t+1) : ℤ)) * ((t:ℤ)+1) =
        (∑ j ∈ range n, u j * (j:ℤ)^(h+1) * (j.choose t : ℤ)) -
        (∑ j ∈ range n, u j * (j:ℤ)^h * (j.choose t : ℤ)) * t := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc, falling, pow_succ]
      ring
    rw [ih (h := h+1) (by omega), ih (h := h) (by omega), zero_mul, sub_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (by omega)

theorem Order.column_zero (o : Order n u k) (a : t < k) : column n u t = 0 := by
  simpa [column] using o.mixed (h := 0) (t := t) (by omega)

end Obstruction
