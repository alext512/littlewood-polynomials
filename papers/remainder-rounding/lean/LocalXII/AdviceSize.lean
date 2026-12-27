import LocalXII.BinSums

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {m k : ℕ}

def digits (k : ℕ) := Nat.log 2 (2*k)+1
def advice (k : ℕ) := 64 * (2*k)^2 * digits k

theorem digits_pos (k : ℕ) : 0 < digits k := Nat.succ_pos _

theorem digits_le (hk : 0 < k) : digits k ≤ 2*k :=
  Nat.log_lt_self 2 (by omega)

theorem advice_coarse (hk : 0 < k) : advice k ≤ (2*k)^9 := by
  have two : 2 ≤ 2*k := by omega
  calc
    _ ≤ (2*k)^6 * (2*k)^2 * (2*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left two 6)) (digits_le hk)
    _ = _ := by ring

theorem advice_bits (hk : 0 < k) : advice k ≤ 2^(9*digits k) := by
  have pos := digits_pos k
  have h : 2*k ≤ 2^digits k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have l : 64 ≤ (2^digits k)^6 :=
    Nat.pow_le_pow_left ((by omega : 2 ≤ 2*k).trans h) 6
  calc
    _ ≤ (2^digits k)^6 * (2^digits k)^2 * (2^digits k) :=
      Nat.mul_le_mul (Nat.mul_le_mul l (Nat.pow_le_pow_left h 2)) Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_add,← pow_succ,← pow_mul,Nat.mul_comm]

theorem advice_room (hk : 0 < k) : responseSpace (advice k) k < 2^advice k := by
  have live : 0 < advice k := by unfold advice; have := digits_pos k; positivity
  have dig := digits_pos k
  have step (i : ℕ) (hi : i ∈ range (k+1)) :
      1+advice k^(i+1) ≤ 2^(1+9*digits k*(k+1)) := by
    have le : i+1 ≤ k+1 := mem_range.mp hi
    calc
      _ ≤ 2*advice k^(k+1) := by
        have := Nat.pow_le_pow_right live le
        have := pow_pos live (k+1)
        omega
      _ ≤ 2*(2^(9*digits k))^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (advice_bits hk) _)
      _ = _ := by rw [pow_add 2 1 (9*digits k*(k+1)),pow_one,pow_mul 2 (9*digits k)]
  unfold responseSpace
  refine (prod_le_pow_card _ _ _ step).trans_lt ?_
  rw [card_range,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have bd : 1 ≤ digits k*(k+1) := Nat.mul_pos dig (Nat.succ_pos _)
  calc
    _ ≤ 10*digits k*(k+1)*(k+1) := by gcongr; nlinarith
    _ ≤ 10*digits k*(2*k)*(2*k) := by gcongr <;> omega
    _ = 10*(2*k)^2*digits k := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide)
      (by positivity)) dig

end Spec

end
end LocalXII
