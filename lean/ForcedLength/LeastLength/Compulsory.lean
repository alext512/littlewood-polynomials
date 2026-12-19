import LeastLength.Products
import LeastLength.Complete

namespace LeastLength
open Finset

/-! The two compulsory divisors and the least eligible power of two. -/

variable {k m n z : ℕ}

def twoPart (n : ℕ) := 2 ^ n.factorization 2
def U (k : ℕ) := 2 ^ (Nat.log 2 k + 1)
def candidate (k m : ℕ) := U k * m

def OddLaw (k z : ℕ) : Prop :=
  ∀ r : Row, Valid r → z ^ ph r < r.1 ^ k → power r ∣ z

def Required (k z : ℕ) := k < twoPart z ∧ OddLaw k z

theorem U_gt (k : ℕ) : k < U k := Nat.lt_pow_succ_log_self (by decide) k
theorem U_pos (k : ℕ) : 0 < U k := Nat.zero_lt_of_lt (U_gt k)

theorem U_dvd (hk : 0 < k) {a : ℕ} (h : k < 2 ^ a) : U k ∣ 2 ^ a := by
  apply Nat.pow_dvd_pow
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro le
  exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
    (Nat.pow_log_le_self _ hk.ne')) h

theorem least_two (hk : 0 < k) :
    IsLeast {x : ℕ | k < x ∧ ∃ a : ℕ, x = 2 ^ a} (U k) := by
  refine ⟨⟨U_gt k,_,rfl⟩,?_⟩
  rintro _ ⟨h,a,rfl⟩
  exact Nat.le_of_dvd (by positivity) (U_dvd hk h)

theorem candidate_gt (hk : 0 < k) (hm : 0 < m) : 1 < candidate k m :=
  lt_of_lt_of_le (lt_of_le_of_lt (show 1 ≤ k from hk) (U_gt k))
    (Nat.le_mul_of_pos_right _ hm)

theorem forced_dvd (hz : 0 < z) (le : z ≤ n) (h : OddLaw k z) :
    forced k n ∣ z := by
  apply factors_dvd hz (fun _ hi => basket_valid hi)
  intro r hr
  exact h r (basket_valid hr) ((Nat.pow_le_pow_left le (ph r)).trans_lt (mem_filter.mp hr).2)

theorem compulsory (hk : 0 < k) (hz : 0 < z) (le : z ≤ n) (h : Required k z) :
    U k * forced k n ∣ z := by
  have odd : Odd (forced k n) := factors_odd (fun _ hi => basket_valid hi)
  have cop : Nat.Coprime (U k) (forced k n) := (Nat.coprime_two_left.mpr odd).pow_left _
  exact cop.mul_dvd_of_dvd_of_dvd ((U_dvd hk h.1).trans (Nat.ordProj_dvd z 2))
    (forced_dvd hz le h.2)

theorem all_shorter (hk : 0 < k) (hz : 0 < z) (le : z ≤ candidate k m)
    (test : m = forced k (candidate k m)) (h : Required k z) :
    candidate k m ∣ z := by
  have hd := compulsory hk hz le h
  rw [← test] at hd
  exact hd

theorem arithmetic_lower (hk : 0 < k) (hz : 0 < z) (h : Required k z) :
    lower k ≤ z := by
  have a : 1 < z := (lt_of_le_of_lt (show 1 ≤ k from hk) h.1).trans_le
    (Nat.le_of_dvd hz (Nat.ordProj_dvd z 2))
  exact (lower_test hk a).mpr (Nat.le_of_dvd hz (forced_dvd hz le_rfl h.2))

end LeastLength
