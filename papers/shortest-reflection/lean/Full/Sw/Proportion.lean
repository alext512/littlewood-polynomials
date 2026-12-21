import Sw.Labels

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {B D h i s ρ C : ℕ}

theorem near_floor (l : h ≤ 23) :
    cap h ≤ 31 ∧ 134981*h+1 ≤ 100000*(cap h+1) := by
  have eq : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 ∨ h=20 ∨ h=21 ∨ h=22 ∨ h=23 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fee_floor (h : ℕ) :
    1000000000*cap h ≤ 9986*134980*h := by
  by_cases lt : h ≤ 23
  · have eq : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
        h = 8 ∨ h = 9 ∨ h = 10 ∨ h = 11 ∨ h = 12 ∨ h = 13 ∨ h = 14 ∨ h = 15 ∨
        h = 16 ∨ h = 17 ∨ h = 18 ∨ h = 19 ∨ h = 20 ∨ h = 21 ∨ h = 22 ∨ h = 23 := by omega
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold cap
  omega

theorem peak_arithmetic (l : 134980*(923521*D) < 100000*B) (h : ℕ) :
    10000*923521*(cap h*D) ≤ 9986*(h*B) := by
  have a := Nat.mul_le_mul_right (923521*D) (fee_floor h)
  have b := Nat.mul_le_mul_left (9986*h) l.le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100000 by decide)
  calc
    _ = 1000000000*cap h*(923521*D) := by ring
    _ ≤ 9986*134980*h*(923521*D) := a
    _ = 9986*h*(134980*(923521*D)) := by ring
    _ ≤ 9986*h*(100000*B) := b
    _ = _ := by ring

theorem cap_arithmetic (l : 100000*B < 134981*(923521*D)) (d : 100000 ≤ D)
    (u : h ≤ 23) : h*B+923521 ≤ 923521*((cap h+1)*D) := by
  have a := Nat.mul_le_mul_right (923521*D) (near_floor u).2
  have b := Nat.mul_le_mul_left h l.le
  rw [add_mul,one_mul] at a
  have g : h*(134981*(923521*D)) = 134981*h*(923521*D) := by ring
  rw [g, mul_left_comm h 100000 B] at b
  rw [show 100000*(cap h+1)*(923521*D) =
    100000*(923521*((cap h+1)*D)) by ring] at a
  omega

theorem cap_length {N : ℕ} (a : Shortest.Cap N C) (hc : C ≤ 31) : N ≤ 31^1151153 := by
  have he : N ≤ 923521*(C+1)*scale31 := by
    unfold Shortest.Cap at a
    rw [← Nat.mul_assoc] at a
    exact (Nat.le_add_right _ _).trans a
  rw [show 1151153 = 6+1151147 by decide,pow_add]
  have hx : 923521*(C+1) ≤ 31^6 := by clear he a; omega
  unfold scale31 at he
  exact he.trans (Nat.mul_le_mul_right _ hx)

theorem bounded_product (u : h ≤ 23) : Shortest.Cap (h*large) (cap h) :=
  cap_arithmetic large_size.2 (le_trans (show 100000 ≤ 31^4 by decide)
    (Nat.pow_le_pow_right (by decide : 0 < 31) (by decide : 4 ≤ 1151147))) u

theorem price_product (h : ℕ) :
    10000*frame31.Q*(cap h*scale31) ≤ 9986*(h*large) :=
  peak_arithmetic large_size.1 h

theorem positive_length (d : 0 < h) : large ≤ h*large ∧ 0 < h*large ∧ 923521 ≤ h*large := by
  have a := Nat.le_mul_of_pos_left large d
  exact ⟨a,Nat.mul_pos d large_window.positive,le_trans
    ((by decide : 923521 ≤ 2^20).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 20 ≤ 5703028))) (large_binary.trans a)⟩

end
end Shortest.Frequency
