import LocalXII.Vector
import Mathlib.Data.Complex.ExponentialBounds

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {n m j D s l : ℕ}

def rate (n j : ℕ) := ((6:ℝ) * max 1 (j:ℝ) / n)^j

theorem rate_nonneg (n j : ℕ) : 0 ≤ rate n j := by unfold rate; positivity

theorem adjacent (j : ℕ) : ((j:ℝ)+1)^j ≤ 3 * (j:ℝ)^j := by
  by_cases z : j = 0
  · subst j; norm_num
  have pos : (0:ℝ) < j := by positivity
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc
    _ = ((j:ℝ)⁻¹ + 1)^j * (j:ℝ)^j := by
      rw [← mul_pow,add_mul,inv_mul_cancel₀ pos.ne',one_mul,add_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (j:ℝ)⁻¹) j).trans ?_
      rw [← Real.exp_nat_mul,mul_inv_cancel₀ pos.ne']
      exact he.le

theorem rate_succ (n : ℕ) (hj : j+1 ≤ D) :
    rate n (j+1) ≤ rate n j * (18 * D / (n:ℝ)) := by
  have hj' : (j:ℝ)+1 ≤ D := by exact_mod_cast hj
  have h : ((j:ℝ)+1)^j ≤ 3 * (max 1 (j:ℝ))^j :=
    (adjacent _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by norm_num))
  unfold rate
  rw [Nat.cast_add,Nat.cast_one,max_eq_right (by simp),pow_succ]
  calc
    _ = (6 / (n:ℝ))^j * ((j:ℝ)+1)^j * ((6 / (n:ℝ)) * (j+1)) := by
      rw [← mul_pow,div_mul_eq_mul_div]
    _ ≤ (6 / (n:ℝ))^j * (3 * (max 1 (j:ℝ))^j) * ((6 / (n:ℝ)) * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
        (mul_le_mul_of_nonneg_left hj' (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [div_pow,div_pow,mul_pow]; ring

theorem rate_raise (n : ℕ) (hj : m+l ≤ D) :
    rate n (m+l) ≤ rate n m * (18 * D / (n:ℝ))^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    exact (rate_succ n (by omega : m+l+1 ≤ D)).trans
      (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

theorem gain_small (hd : 1 ≤ D) (long : 100*D^7 ≤ n) : 18 * (D:ℝ)^7 / n ≤ 1 := by
  have npos : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by positivity) long
  have long' : 100 * (D:ℝ)^7 ≤ n := by exact_mod_cast long
  apply (div_le_one npos).mpr
  linarith [show (0:ℝ) ≤ (D:ℝ)^7 by positivity]

end
end LocalXII
