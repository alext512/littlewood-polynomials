import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset
namespace Reflection

/-- All functions are read only at indices less than the supplied length. -/
def Signs (n : ℕ) (f : ℕ → ℤ) := ∀ j < n, f j = 1 ∨ f j = -1

def moment (n : ℕ) (f : ℕ → ℤ) (i : ℕ) := ∑ j ∈ range n, f j * (j : ℤ)^i

def Vanishes (n r : ℕ) (f : ℕ → ℤ) := ∀ i < r, moment n f i = 0

def Exact (n r : ℕ) (f : ℕ → ℤ) := Vanishes n r f ∧ moment n f r ≠ 0

def turn (n i : ℕ) := n - 1 - i

def Signed (n : ℕ) (a : ℤ) (f : ℕ → ℤ) := ∀ j < n, f (turn n j) = a * f j

def Prescribed (n r : ℕ) (f : ℕ → ℤ) := Signed n ((-1)^r) f

def Palindrome (n : ℕ) (f : ℕ → ℤ) := ∀ j < n, f (turn n j) = f j

variable {i n r s : ℕ} {f : ℕ → ℤ}

theorem Vanishes.lower (h : Vanishes n r f) (le : s ≤ r) : Vanishes n s f :=
  fun _ a => h _ (lt_of_lt_of_le a le)

theorem Exact.not_higher (h : Exact n r f) : ¬ Vanishes n (r+1) f :=
  fun a => h.2 (a r (by omega))

theorem turn_lt (h : i < n) : turn n i < n := by unfold turn; omega

theorem turn_sum (h : i < n) : turn n i + i + 1 = n := by unfold turn; omega

theorem turn_turn (h : i < n) : turn n (turn n i) = i := by unfold turn; omega

theorem odd_turn (h : Odd n) : n/2 < n ∧ turn n (n/2) = n/2 := by
  obtain ⟨k,h⟩ := h
  unfold turn
  omega

theorem turn_fix (h : i < n) (ho : Odd n) : turn n i = i ↔ i = n/2 := by
  obtain ⟨k,a⟩ := ho
  unfold turn
  omega

theorem prescribed_even (hr : Even r) : Prescribed n r f ↔ Palindrome n f := by
  simp only [Prescribed, Signed, Palindrome, hr.neg_one_pow, one_mul]

theorem prescribed_odd (hr : Odd r) : Prescribed n r f ↔ Signed n (-1) f := by
  simp only [Prescribed, hr.neg_one_pow]

theorem sign_square (r : ℕ) : (-1 : ℤ)^r * (-1)^r = 1 := by rw [← mul_pow]; simp

theorem sign_cases (r : ℕ) : (-1 : ℤ)^r = 1 ∨ (-1 : ℤ)^r = -1 := by
  rcases Nat.even_or_odd r with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

end Reflection
