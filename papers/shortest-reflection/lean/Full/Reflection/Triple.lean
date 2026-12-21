import Reflection.Layout

namespace Reflection

/-- At fixed D these are exactly the alternatives in (16). -/
def Shape (D : ℕ) (x y z : ℤ) :=
  (x = D ∧ y = -(D : ℤ) ∧ z = 0) ∨ (x = -(D : ℤ) ∧ y = D ∧ z = 0)

variable {D n m i t : ℕ} {x y z : ℤ} {f : ℕ → ℤ}

theorem odd_options (hd : 0 < D) (odd : (x : ZMod 2) = 1)
    (bound : |x| < 2*(D : ℤ)) (div : (D : ℤ) ∣ x) :
    x = D ∨ x = -(D : ℤ) := by
  have nz : x ≠ 0 := by
    intro e
    rw [e, Int.cast_zero] at odd
    exact zero_ne_one odd
  obtain ⟨k,hk⟩ := div
  have hp : (0 : ℤ) < D := by omega
  obtain ⟨l,u⟩ := abs_lt.mp bound
  have up : k < 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hp.le
    linarith
  have lo : -2 < k := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left h hp.le
    linarith
  have non : k ≠ 0 := by
    intro eq
    exact nz (by rw [hk,eq,mul_zero])
  rcases (show k = 1 ∨ k = -1 by omega) with a|a <;> simp [hk,a]

/-- Only the first two parities and divisibilities are needed.
The last absolute bound and exact balance force the final zero. -/
theorem shape_of_bounds (hd : 0 < D) (ox : (x : ZMod 2) = 1) (oy : (y : ZMod 2) = 1)
    (bx : |x| < 2*(D : ℤ)) (by' : |y| < 2*(D : ℤ)) (bz : |z| < 2*(D : ℤ))
    (dx : (D : ℤ) ∣ x) (dy : (D : ℤ) ∣ y) (bal : x + y + z = 0) :
    Shape D x y z := by
  unfold Shape
  obtain ⟨_,_⟩ := abs_lt.mp bz
  rcases odd_options hd ox bx dx with h|h <;>
    rcases odd_options hd oy by' dy with g|g <;> omega

theorem size_odd (a : (sites n (3*m) i).card = 2*t+1) (h : Signs n f) :
    (weight n (3*m) f i : ZMod 2) = 1 := by
  rw [h.residue, a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]

theorem Shape.opposite (a : Shape D x y z) (hd : 0 < D) : x ≠ y := by
  unfold Shape at a
  omega

theorem Shape.difference (a : Shape D x y z) (hd : 0 < D) :
    ¬(3*(D : ℤ) ∣ x-z) := by
  rintro ⟨w,e⟩
  have hn : (D : ℤ) ≠ 0 := by omega
  have d : 1 = 3*w ∨ -1 = 3*w := by
    rcases a with ⟨g,_,hz⟩|⟨g,_,hz⟩
    · left
      apply mul_left_cancel₀ hn
      rw [mul_one, ← mul_assoc, mul_comm (D : ℤ) 3, ← e, g, hz, sub_zero]
    · right
      apply mul_left_cancel₀ hn
      rw [mul_neg_one, ← mul_assoc, mul_comm (D : ℤ) 3, ← e, g, hz, sub_zero]
  omega

end Reflection
