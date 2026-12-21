import Reflection.PowerSum

open Finset
namespace Reflection

/-- Concatenation with the appropriately signed reversal. -/
def double (n r : ℕ) (f : ℕ → ℤ) (i : ℕ) :=
  if i < n then f i else (-1)^r * f (turn (2*n) i)

variable {n r i : ℕ} {f : ℕ → ℤ}

theorem double_signs (h : Signs n f) (r : ℕ) : Signs (2*n) (double n r f) := by
  intro j hj
  unfold double
  split
  · exact h _ (by assumption)
  · have e : turn (2*n) j < n := by unfold turn; omega
    rcases sign_cases r with a|a <;> rcases h _ e with b|b <;> simp [a,b]

theorem double_reflect (n r : ℕ) (f : ℕ → ℤ) :
    Prescribed (2*n) r (double n r f) := by
  intro j hj
  unfold double
  by_cases a : j < n
  · have e : ¬turn (2*n) j < n := by unfold turn; omega
    rw [if_neg e, if_pos a, turn_turn hj]
  · have e : turn (2*n) j < n := by unfold turn; omega
    rw [if_pos e, if_neg a, ← mul_assoc, sign_square, one_mul]

theorem double_sum (n r : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    moment (2*n) (double n r f) i =
      moment n f i + (-1)^r * moved n f ((2*n : ℤ)-1) i := by
  unfold moment
  rw [show 2*n = n+n by omega, sum_range_add]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun j hj => by rw [double, if_pos (mem_range.mp hj)]
  · rw [← sum_range_reflect, moved, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have lt := mem_range.mp hj
    have e : turn (2*n) (n+(n-1-j)) = j := by unfold turn; omega
    have g : ((n + (n-1-j) : ℕ) : ℤ) = 2*(n : ℤ)-1-j := by omega
    rw [double, if_neg (by omega : ¬n+(n-1-j) < n), e, g, mul_assoc]

theorem Vanishes.double_lower (h : Vanishes n r f) :
    Vanishes (2*n) r (double n r f) := by
  intro i hi
  rw [double_sum, h.move hi.le, h i hi, mul_zero, mul_zero, add_zero]

theorem Vanishes.leading (h : Vanishes n r f) :
    moment (2*n) (double n r f) r = 2 * moment n f r := by
  rw [double_sum, h.move le_rfl, ← mul_assoc, sign_square, one_mul, two_mul]

theorem Exact.doubled (h : Exact n r f) : Exact (2*n) r (double n r f) :=
  ⟨h.1.double_lower, by rw [h.1.leading]; exact mul_ne_zero (by decide) h.2⟩

theorem doubling (h : Signs n f) (o : Vanishes n r f) :
    Signs (2*n) (double n r f) ∧ Prescribed (2*n) r (double n r f) ∧
    Vanishes (2*n) r (double n r f) ∧ moment (2*n) (double n r f) r = 2*moment n f r :=
  ⟨double_signs h r, double_reflect _ _ _, o.double_lower, o.leading⟩

end Reflection
