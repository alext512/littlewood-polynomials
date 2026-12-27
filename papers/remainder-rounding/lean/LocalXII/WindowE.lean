import LocalXII.PricesE
import Mathlib.Data.Complex.ExponentialBounds

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j : ℕ}

def rootCost (k : ℕ) := ⌈2 * Real.sqrt k⌉₊

def floorLog (k : ℕ) : ℝ := rootCost k * Real.log 2

def rate (n k : ℕ) := max (logB n k) (floorLog k)

def Z (n k : ℕ) := Real.exp (rate n k)

theorem Z_max (n k : ℕ) : Z n k = max (B n k) ((2:ℝ)^rootCost k) := by
  rw [Z,rate,Real.exp_strictMono.monotone.map_max,floorLog,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  rfl

theorem floor_le (k : ℕ) : 2 * Real.sqrt k * Real.log 2 ≤ floorLog k :=
  mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg (by norm_num))

theorem root_le (n k : ℕ) : 2 * Real.sqrt k * Real.log 2 ≤ rate n k :=
  (floor_le k).trans (le_max_right _ _)

theorem floor_one (hk : 0 < k) : 1 ≤ floorLog k := by
  have s : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  exact le_trans (b := 2*1*(1/2:ℝ)) (by norm_num) <|
    (mul_le_mul (by linarith : (2:ℝ)*1 ≤ 2*Real.sqrt k)
      (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2)
      (by norm_num) (by positivity)).trans (floor_le k)

theorem rate_one (n : ℕ) (hk : 0 < k) : 1 ≤ rate n k :=
  (floor_one hk).trans (le_max_right _ _)

theorem rate_pos (n : ℕ) (hk : 0 < k) : 0 < rate n k :=
  lt_of_lt_of_le zero_lt_one (rate_one n hk)

theorem Z_one (n : ℕ) (hk : 0 < k) : 1 < Z n k :=
  Real.one_lt_exp_iff.mpr (rate_pos n hk)

theorem sqrt_rate (n k : ℕ) : Real.sqrt k ≤ rate n k := by
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2*Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Real.sqrt_nonneg (k:ℝ))
  linarith [root_le n k]

def radius (k : ℕ) := (2*k)^4

theorem local_power (hk : 0 < k) (hd : IsPrimePow d) (lt : floorLog k ≤ score k d) :
    d ≤ radius k := by
  have l := floor_one hk
  have b := power_bound (zero_lt_one.trans_le l) hd lt
  have v : (d:ℝ) ≤ (4*k)^2 :=
    b.trans (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) l) 2)
  have w : d ≤ (4*k)^2 := by exact_mod_cast v
  apply w.trans
  rw [radius,show 4 = 2*2 from rfl,pow_mul]
  gcongr
  nlinarith

end Spec

end
end LocalXII
