import Symmetry.Scales

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The integer comparisons keep every stride in range, also
at t=8. The 29th-power divisibility retains substantial slack. -/

variable {t s k L Z n a b d : ℕ}

def window (t k L : ℕ) := 29*L + 2^(651000*t)*(29*L)*k

theorem sum_budget (h : a ≤ 2^d) (g : b ≤ 2^d) : a+b ≤ 2^(d+1) := by
  rw [pow_succ',two_mul]
  exact Nat.add_le_add h g

theorem base29 (p : 0 < t) (e : s = 135488*t) : 2^(657000*t) ≤ 29^(s-7) := by
  calc
    _ ≤ 2^(97*(6774*t)) := n_two_le (by omega)
    _ = (2^97)^(6774*t) := by rw [pow_mul]
    _ ≤ (29^20)^(6774*t) :=
      Nat.pow_le_pow_left (by decide : 2^97 ≤ 29^20) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem integer_gap (p : 0 < t) (e : s = 135488*t) :
    2*(2:ℝ)^(650000*t) < 29^(s-7) := by
  rw [← pow_succ']
  apply (r_two_lt (by omega : 650000*t+1 < 657000*t)).trans_le
  exact_mod_cast base29 p e

theorem stride_margin (p : 0 < t) :
    (2:ℝ)^1 * 2^(650000*t) < ((2^(651000*t):ℕ):ℝ)^1 := by
  push_cast
  rw [← pow_add,pow_one]
  exact r_two_lt (by omega)

theorem step_margin (h : Setup t s k L Z n) :
    (2:ℝ)^7 * 2^k < ((2^(651000*t):ℕ):ℝ)^7 := by
  push_cast
  rw [← pow_add,← pow_mul]
  exact r_two_lt (by have := h.positive; rw [h.k_eq]; omega)

namespace Setup

theorem period_window (h : Setup t s k L Z n) : window t k L ≤ 2^(656000*t) := by
  have p := h.positive
  have a : 29*L ≤ 2^(655700*t) := h.per_size.trans (n_two_le (by omega))
  have b : 2^(651000*t)*(29*L)*k ≤ 2^(655700*t) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.per_size)
      ((Nat.le_add_right k 200).trans h.k_size)).trans ?_
    rw [← pow_add, ← pow_add]
    exact n_two_le (by omega)
  exact (sum_budget a b).trans (n_two_le (by omega))

theorem test_fit (h : Setup t s k L Z n) (small : a ≤ k*(29*L)) :
    window t k L + a ≤ n := by
  have p := h.positive
  have bound : a ≤ 2^(656000*t) := by
    refine small.trans ((Nat.mul_le_mul ((Nat.le_add_right k 200).trans h.k_size)
      h.per_size).trans ?_)
    rw [← pow_add]
    exact n_two_le (by omega)
  exact (sum_budget h.period_window bound).trans
    ((n_two_le (by omega : 656000*t+1 ≤ 657000*t)).trans h.lower)

theorem test_delta (h : Setup t s k L Z n) :
    window t k L + (delta 29 ^ k).natDegree ≤ n := by
  apply h.test_fit
  rw [Nat.mul_comm k]
  exact (dp_le _ _).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h.short))

theorem test_vand (h : Setup t s k L Z n) :
    window t k L + (stencil 29 (9344*t) L).natDegree ≤ n := by
  apply h.test_fit
  apply (stencil_degree _ _ _).trans
  rw [← h.fine_order,← Nat.mul_assoc _ 29 L]
  apply Nat.mul_le_mul_right
  omega

end Setup

end

end Symmetry
