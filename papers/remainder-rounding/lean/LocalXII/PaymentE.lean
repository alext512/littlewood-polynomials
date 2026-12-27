import LocalXII.FirstOffer

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {n k D d : ℕ}

theorem large_second (hd : 2 ≤ D) (long : (2*D)^100 ≤ n) :
    6*D^12 ≤ n ∧ P₀ D * ((D:ℝ)^7 + logSlack (1/2)) ≤ n*(1/2:ℝ) := by
  constructor
  · rw [mul_pow] at long
    exact (Nat.mul_le_mul (by decide : 6 ≤ 2^100)
      (Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 12 ≤ 100))).trans long
  have two : (2:ℝ) ≤ D := by exact_mod_cast hd
  have lg : logSlack (1/2) ≤ 4 := by
    unfold logSlack
    exact (Real.log_le_self (by norm_num)).trans (by norm_num)
  have dp : (1:ℝ) ≤ D := by linarith
  have h := pow_le_pow_right₀ dp (by decide : 2 ≤ 7)
  have h' := pow_le_pow_right₀ dp (by decide : 7 ≤ 10)
  have z : (D:ℝ)^7 + logSlack (1/2) ≤ (2*D:ℝ)^10 * (1/2) := by
    rw [mul_pow]
    linarith only [lg,h,h',pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) two 2]
  have cap : (2*D:ℝ)^100 ≤ n := by exact_mod_cast long
  apply le_trans _ (mul_le_mul_of_nonneg_right cap (by norm_num))
  rw [P₀,show 100 = 90+10 by decide,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left z (by positivity)

theorem large_first (hk : 0 < k) (long : ((2*k:ℝ)^2100)*Z n k ≤ n) :
    100*(D₀ k:ℝ)^42*Z n k ≤ n ∧ (2*D₀ k)^100 ≤ n := by
  have high : (2*D₀ k)^100 ≤ (2*k)^2100 := by
    have d : 2*D₀ k ≤ (2*k)^21 := by
      rw [show 21=20+1 by decide,pow_succ']
      exact Nat.mul_le_mul (by omega) (D₀_bound hk)
    exact (Nat.pow_le_pow_left d 100).trans_eq (by rw [← pow_mul])
  have z := Z_one n hk
  constructor
  · have h : 100*(D₀ k)^42 ≤ (2*D₀ k)^100 := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right ((K_pos hk).trans_le (K_le_D₀ hk)) (by decide))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans high) (zero_le_one.trans z.le)).trans long
  · have h := (le_mul_of_one_le_right (by positivity : 0 ≤ (2*k:ℝ)^2100) z.le).trans long
    exact high.trans (by exact_mod_cast h)

end Spec

end
end LocalXII
