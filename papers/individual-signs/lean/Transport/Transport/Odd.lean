import Transport.Motion
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic

/-! The number of copies is computed from the coefficient, including for
negative coefficients and the two unit values. -/
namespace Transport

open Finset

def Sign (z : ℤ) : Prop := z = 1 ∨ z = -1

theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [Sign]

theorem sign_neg {a : ℤ} (ha : Sign a) : Sign (-a) := by
  rcases ha with rfl | rfl <;> simp [Sign]

theorem sign_square {a : ℤ} (ha : Sign a) : a * a = 1 := by
  rcases ha with rfl | rfl <;> simp [Sign]

def count (a : ℤ) : ℕ := (a.natAbs - 1) / 2

theorem odd_sign {a : ℤ} (ha : Odd a) : Sign a.sign := by
  obtain ⟨b, hb⟩ := ha
  by_cases hp : 0 < a
  · exact Or.inl (Int.sign_eq_one_of_pos hp)
  · exact Or.inr (Int.sign_eq_neg_one_of_neg (by omega))

theorem count_exact {a : ℤ} (ha : Odd a) : 1 + 2 * count a = a.natAbs := by
  obtain ⟨b, hb⟩ := ha
  unfold count
  omega

theorem recover {a : ℤ} (ha : Odd a) (p : ℤ) (h : ℕ) :
    a.sign * p ^ h + (∑ _ : Fin (count a), 2 * a.sign * p ^ h) = a * p ^ h := by
  have hc : (1 : ℤ) + 2 * (count a : ℤ) = ↑a.natAbs := by
    have := count_exact ha
    omega
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = a.sign * (1 + 2 * (count a : ℤ)) * p ^ h := by ring
    _ = _ := by rw [hc, Int.sign_mul_natAbs]

end Transport
