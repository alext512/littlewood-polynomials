import LocalXII.AdviceDecide

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

def exponent (a : ℕ) := max 4716 (100*(a+1))
def input (n : ℕ) := digits n + 2

theorem input_big (n : ℕ) : 2 ≤ input n := by unfold input; omega

set_option exponentiation.threshold 5000 in
theorem split_length (hk : 0 < k) (cond : k < Spec.T n)
    (len : (2*k:ℝ)^exponent a * B n k ≤ n) :
    (2*k:ℝ)^4716 * B n k ≤ n ∧ ((2*k)^a*2)^100 ≤ n ∧ 2*k ≤ input n ^ 3 := by
  have two : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have short : (2*k:ℝ)^4716 * B n k ≤ n :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ two (by unfold exponent; omega))
      ((by norm_num : (0:ℝ) ≤ 1).trans (B_one n hk).le)).trans len
  have small : (2*k)^exponent a ≤ n := by
    exact_mod_cast (show (2*k:ℝ)^exponent a ≤ n from
      (le_mul_of_one_le_right (by positivity) (B_one n hk).le).trans len)
  have bound : (2*k)^a*2 ≤ (2*k)^(a+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have price := Nat.pow_le_pow_left bound 100
  rw [← pow_mul] at price
  refine ⟨short,price.trans ((Nat.pow_le_pow_right (by omega)
    (show (a+1)*100 ≤ exponent a by unfold exponent; omega)).trans small),?_⟩
  have hn : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h,Spec.T] at cond
    omega
  have req : required k 0 n ≤ n := by
    apply max_le short
    norm_num
  have low := (log_guard hk req).trans (pow_le_pow_left₀ (Real.log_natCast_nonneg n)
    (digits_log hn) 2)
  have sk : k ≤ digits n ^ 2 := by exact_mod_cast low
  rw [show 3=2+1 by rfl,pow_succ']
  exact Nat.mul_le_mul (input_big n) (sk.trans (Nat.pow_le_pow_left (by unfold input; omega) _))

end Advice

end
end LocalXII
