import LocalXII.ForcedE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k t a : ℕ}

set_option exponentiation.threshold 1024 in
theorem small_cost (hn : 0 < n) (hk : 0 < k) (t0 : rootCost k = t+1)
    (ht : 0 < t) (sz : t^2 ≤ 4*k) (cap : 2*t ≤ (2*k)^2)
    (small : B n k < 2^t) :
    (2^rootCost k)^2 ≤ (2*k)^516*n := by
  have div := central_bound hn ht fun _ _ pr u v w => pp_through hk sz small pr u v w
  have a : (2*t)^257 ≤ (2*k)^514 := (Nat.pow_le_pow_left cap 257).trans_eq (by rw [← pow_mul])
  have b : 4 ≤ (2*k)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ 2*k) 2
  rw [t0,pow_succ 2 t,pow_two,show 516 = 2+514 by decide,pow_add]
  calc
    _ = 4 * (4^t) := by
      rw [show 4^t = (2^t)^2 by rw [← pow_mul,mul_comm t,pow_mul]; rfl]
      ring
    _ ≤ (2*k)^2 * ((2*t)^257*n) := Nat.mul_le_mul b div
    _ ≤ _ := by rw [mul_assoc ((2*k)^2)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)

theorem inflate (hk : 0 < k) (long : (2*k:ℝ)^(2*a+516)*B n k ≤ n) :
    (2*k:ℝ)^a * Z n k ≤ n := by
  have big := B_one n hk
  have bp := zero_lt_one.trans big
  have non : 0 < (2*k:ℝ) := by positivity
  have high := (le_mul_of_one_le_right (pow_nonneg non.le _) big.le).trans long
  have hn : 0 < n := by exact_mod_cast (pow_pos non _).trans_le high
  have base : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have pay : (2*k:ℝ)^a * (2*B n k) ≤ n := by
    rw [← mul_assoc]
    have h : (2*k:ℝ)^a * 2 ≤ (2*k:ℝ)^(2*a+516) := by
      calc
        _ ≤ (2*k:ℝ)^a * (2*k) := by gcongr; exact_mod_cast (show 2 ≤ 2*k by omega)
        _ = (2*k:ℝ)^(a+1) := (pow_succ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ base (by omega)
    exact (mul_le_mul_of_nonneg_right h bp.le).trans long
  rw [Z_max,mul_max_of_nonneg _ _ (pow_nonneg non.le _)]
  refine max_le ((mul_le_mul_of_nonneg_left (by linarith only [bp] : B n k ≤ 2 * B n k)
    (pow_nonneg non.le a)).trans pay) ?_
  obtain ⟨t,t0,ht,sz,cap⟩ := floor_pred hk
  rcases le_or_gt ((2:ℝ)^t) (B n k) with cheap|small
  · rw [t0,pow_succ']
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left cheap (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg non.le a)).trans pay
  have h : ((2:ℝ)^rootCost k)^2 ≤ (2*k:ℝ)^516*n := by
    exact_mod_cast small_cost hn hk t0 ht sz cap small
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul]
  calc
    _ ≤ (2*k:ℝ)^(a*2)*((2*k)^516*n) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2*k:ℝ)^(2*a+516)*n := by rw [Nat.mul_comm a 2,pow_add,mul_assoc]
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right high (by positivity)

end Spec

end
end LocalXII
