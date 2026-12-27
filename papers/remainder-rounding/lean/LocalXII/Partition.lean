import SignReserve.Signed

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- All but the last block have width w. Absorb the remainder in the last. -/
def cut (w l t : ℕ) := if t < l/w then w*t else l
def which (w l i : ℕ) := min (i/w) (l/w-1)
def len (w l t : ℕ) := cut w l (t+1) - cut w l t

variable {w l i t : ℕ}

theorem floor_bounds (pos : 0 < w) (i : ℕ) :
    w*(i/w) ≤ i ∧ i < w*(i/w+1) := by
  have := Nat.mod_add_div i w
  have := Nat.mod_lt i pos
  rw [mul_add,mul_one]
  omega

theorem has_block (pos : 0 < w) (fit : w ≤ l) : 0 < l/w := by
  exact Nat.div_pos fit pos

theorem cut_zero (w l : ℕ) (pos : 0 < w) (fit : w ≤ l) : cut w l 0 = 0 := by
  simp [cut,has_block pos fit]

theorem cut_end (w l : ℕ) : cut w l (l/w) = l := by simp [cut]

theorem cut_le (w l t : ℕ) : cut w l t ≤ l := by
  rw [cut]
  split
  next h => exact (Nat.mul_le_mul_left w h.le).trans (Nat.mul_div_le _ _)
  exact le_rfl

theorem cut_big (fit : w ≤ l) (ht : t ≠ 0) : w ≤ cut w l t := by
  unfold cut
  split
  · exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)
  · exact fit

theorem cut_step (pos : 0 < w) (ht : t < l/w) :
    cut w l t + len w l t = cut w l (t+1) ∧ w ≤ len w l t ∧ len w l t ≤ 2*w := by
  have ge := (Nat.mul_le_mul_left w (show t+1 ≤ l/w from ht)).trans (Nat.mul_div_le l w)
  rw [mul_add,mul_one] at ge
  unfold len
  rw [cut,if_pos ht,cut]
  split
  · rw [mul_add,mul_one]
    omega
  next p =>
    have ub := (floor_bounds pos l).2
    rw [show l/w = t+1 by omega,mul_add,mul_one,mul_add,mul_one] at ub
    omega

theorem which_ok (pos : 0 < w) (fit : w ≤ l) (lt : i < l) :
    which w l i < l/w ∧ cut w l (which w l i) ≤ i ∧ i < cut w l (which w l i+1) := by
  have hp := has_block pos fit
  have he : which w l i < l/w := by unfold which; omega
  refine ⟨he,?_,?_⟩
  · rw [cut,if_pos he]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le i w)
  · rw [cut]
    split
    next ht =>
      rw [show which w l i = i/w by unfold which at *; omega]
      exact (floor_bounds pos i).2
    exact lt

theorem which_eq (pos : 0 < w) (ht : t < l/w)
    (lo : cut w l t ≤ i) (hi : i < cut w l (t+1)) : which w l i = t := by
  rw [cut,if_pos ht] at lo
  have left : t ≤ i/w := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact lo)
  unfold which
  rw [cut] at hi
  split at hi
  · have right : ¬ t+1 ≤ i/w := by
      rwa [Nat.le_div_iff_mul_le pos,mul_comm,not_le]
    omega
  · omega

end
end LocalXII
