import LocalXII.Rate
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {x δ p : ℝ} {w : ℕ}

def logSlack (δ : ℝ) := Real.log (2/δ)

theorem log_lower (u : 0 < δ) (le : δ ≤ 1) : 1/2 ≤ logSlack δ := by
  refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2 / δ from (le_div_iff₀ u).mpr (by linarith)))
  linarith [Real.log_two_gt_d9]

theorem natural_log_cost (pos : 0 < w) :
    (Nat.log 2 w:ℝ) ≤ 2*Real.log w := by
  have b : (2:ℝ)^Nat.log 2 w ≤ w := by exact_mod_cast Nat.pow_log_le_self 2 pos.ne'
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at l
  have h : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith only [l,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 w))]

theorem endpoint_log (u : 0 < δ) (le : δ ≤ 1) (p0 : 2 ≤ p) (pos : 0 < w)
    (bound : (w:ℝ) ≤ 4*p^2*logSlack δ/δ) :
    1 + (Nat.log 2 (2*w):ℝ) ≤ 32*p*logSlack δ := by
  have l := log_lower u le
  have lp : 0 < logSlack δ := by linarith
  have t : ((2*w:ℕ):ℝ) ≤ 4*p^2 * logSlack δ * (2/δ) := by
    push_cast
    convert mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 2 by norm_num) using 1
    ring
  have z := Real.log_le_log (by positivity) t
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) lp.ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at z
  have l0 : Real.log 4 ≤ 4-1 := Real.log_le_sub_one_of_pos (by norm_num)
  have l1 := Real.log_le_sub_one_of_pos (show 0 < p by linarith)
  have l2 := Real.log_le_sub_one_of_pos lp
  change _ ≤ _ + logSlack δ at z
  push_cast at z
  have m := natural_log_cost (show 0 < 2*w by omega)
  push_cast at m
  nlinarith only [z,l0,l1,l2,m,l,p0, mul_le_mul_of_nonneg_right p0 lp.le,
    mul_le_mul_of_nonneg_left l (show 0 ≤ p by linarith)]

theorem dyadic_choice (large : 1 < x) :
    ∃ j : ℕ, x ≤ ((2^j:ℕ):ℝ) ∧ ((2^j:ℕ):ℝ) ≤ 4*x := by
  let m := ⌈x⌉₊
  have u : x ≤ m := Nat.le_ceil _
  have g : 1 < m := by exact_mod_cast (large.trans_le u)
  have t := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) g
  have p := Nat.clog_pos (by decide : 1 < 2) g
  have z : 2^Nat.clog 2 m ≤ 2*m := by
    have := Nat.mul_le_mul_left 2 t.le
    rwa [← pow_succ',show (Nat.clog 2 m).pred + 1 = Nat.clog 2 m from Nat.succ_pred_eq_of_pos p] at this
  refine ⟨Nat.clog 2 m,u.trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m),
    (Nat.cast_le (α:=ℝ)).mpr z |>.trans ?_⟩
  have b : (m:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
  push_cast
  linarith

end
end LocalXII
