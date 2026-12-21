import Reflection.Words

open Finset
namespace Reflection

/-- Raw moment of the affine reversal, using the original signs. -/
def moved (n : ℕ) (f : ℕ → ℤ) (C : ℤ) (i : ℕ) :=
  ∑ j ∈ range n, f j * (C - (j : ℤ))^i

variable {n r i : ℕ} {a : ℤ} {f : ℕ → ℤ}

theorem expand (n : ℕ) (f : ℕ → ℤ) (C : ℤ) (i : ℕ) :
    moved n f C i = ∑ t ∈ range (i+1),
      moment n f t * ((-1)^t * C^(i-t) * (i.choose t : ℤ)) := by
  rw [moved]
  simp only [sub_eq_add_neg, add_comm C, add_pow, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [moment, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [neg_pow]
  ring

theorem Vanishes.move (a : Vanishes n r f) (hi : i ≤ r) (C : ℤ) :
    moved n f C i = (-1)^i * moment n f i := by
  rw [expand, sum_range_succ]
  have zero : ∑ t ∈ range i,
      moment n f t * ((-1)^t * C^(i-t) * (i.choose t : ℤ)) = 0 := by
    exact sum_eq_zero fun t ht => by rw [a t (lt_of_lt_of_le (mem_range.mp ht) hi), zero_mul]
  rw [zero, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
    mul_comm]

theorem cast_turn (hi : i < n) : (turn n i : ℤ) = (n : ℤ) - 1 - i := by
  have := turn_sum hi
  omega

theorem Signed.moved (sig : Signed n a f) (i : ℕ) :
    moved n f ((n : ℤ)-1) i = a * moment n f i := by
  rw [Reflection.moved, ← sum_range_reflect, moment, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  change f (turn n j) * ((n : ℤ) - 1 - (turn n j : ℤ))^i = _
  rw [sig j h, cast_turn h, sub_sub_cancel, mul_assoc]

theorem Exact.sign (ex : Exact n r f) (sig : Signed n a f) : a = (-1)^r := by
  exact mul_right_cancel₀ ex.2 ((sig.moved _).symm.trans (ex.1.move le_rfl _))

end Reflection
