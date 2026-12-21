import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! Segmented sieve in ordinary natural numbers. The numerals themselves
are reduced by the kernel. Bit positions and all bounds are proved here. -/
namespace Shortest.Sieve
variable {s i j d k l : ℕ}

def ones (l : ℕ) := ((1:ℕ) <<< l) - 1

theorem ones_pow (l : ℕ) : ones l = 2^l-1 := by rw [ones,Nat.shiftLeft_eq,one_mul]

@[simp] theorem test_ones (l i : ℕ) : (ones l).testBit i = decide (i < l) := by
  rw [ones_pow,Nat.testBit_two_pow_sub_one]

def stride (k d : ℕ) : ℕ := ones (k*d)/ones d

theorem stride_mul (k : ℕ) (hd : 0 < d) : stride k d * ones d = ones (k*d) := by
  unfold stride
  apply Nat.div_mul_cancel
  have he : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  induction k with
  | zero => simp [ones_pow]
  | succ k ih =>
    have e : ones ((k+1)*d) = ones (k*d) * 2^d + ones d := by
      rw [Nat.succ_mul,ones_pow,ones_pow,ones_pow,pow_add,Nat.sub_mul,one_mul]
      have h := Nat.two_pow_pos (k*d)
      have := Nat.mul_le_mul_right (2^d) h
      omega
    rw [e]
    exact Nat.dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

theorem stride_succ (k : ℕ) (hd : 0 < d) : stride (k+1) d = 2^d * stride k d + 1 := by
  have hh : 1 < 2^d := Nat.one_lt_two_pow hd.ne'
  apply Nat.eq_of_mul_eq_mul_right (by rw [ones_pow d]; omega : 0 < ones d)
  rw [stride_mul _ hd,add_mul _ _ (ones d),mul_assoc,stride_mul _ hd,one_mul,
      Nat.succ_mul,ones_pow,ones_pow,ones_pow,pow_add,Nat.mul_sub,mul_one,Nat.mul_comm (2^d)]
  have he := Nat.mul_le_mul_right (2^d) (Nat.two_pow_pos (k*d))
  omega

theorem test_stride (hd : 0 < d) (hi : i < k*d) :
    (stride k d).testBit i = true ↔ d ∣ i := by
  induction k generalizing i with
  | zero => rw [zero_mul] at hi; omega
  | succ k ih =>
    rw [Nat.succ_mul] at hi
    rw [stride_succ _ hd,Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow hd.ne')]
    split
    next h =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero _,fun e => by
        by_contra hn
        have := Nat.le_of_dvd (by omega) e
        omega⟩
    next h =>
      rw [ih (by omega)]
      constructor
      · intro he
        simpa only [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add he (dvd_refl d)
      exact fun he => Nat.dvd_sub he (dvd_refl d)

def mask (s l d : ℕ) :=
  stride (l/d+1) d <<< (if s=0 then d+d else (d-s%d)%d)

theorem striding (hd : 0 < d) (hi : i < l) (a : ℕ) :
    ((stride (l/d+1) d <<< a).testBit i = true) ↔ a ≤ i ∧ d ∣ (i-a) := by
  have h : l < (l/d+1)*d := by rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hd
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff,test_stride hd (by omega)]

end Shortest.Sieve
