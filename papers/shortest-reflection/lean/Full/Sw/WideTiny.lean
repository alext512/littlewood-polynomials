import Sw.WideLimit

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

theorem squared_cost (pn : 2^5703028 ≤ n) :
    100^2 * 2^363 * (2^82:ℝ)^2 * (log n)^3 < n := by
  have a : (2:ℝ)^542*(log n)^3 ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 542 ≤ 5702937))
      (pow_nonneg (Real.log_natCast_nonneg _) 3)) (cubic pn)
  have f : (1:ℝ) < n := by exact_mod_cast enough pn
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num)
    (pow_pos (Real.log_pos f) _)) a

theorem tiny (pn : 2^5703028 ≤ n) :
    100 * √(limit n) * (2^82*log n) < 1 := by
  have pos : 0 < (n:ℝ) := lt_trans zero_lt_one (by exact_mod_cast enough pn)
  have sq : (100 * √(limit n) * (2^82*log n))^2 < 1 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (proper _),limit]
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_lt_one pos]
    linarith only [squared_cost pn]
  nlinarith only [sq,sq_nonneg (100 * √(limit n) * (2^82*log n)-1)]

theorem tiny_cost (pn : 2^5703028 ≤ n) (k' : k ≤ 1028812880431) :
    100 * √(limit n) * cost n k < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left (charge k' (enough pn)).2.1.le (by positivity))
    (tiny pn)

theorem root_bound (pn : 2^5703028 ≤ n) : √(limit n) < 1/100 := by
  have m := (charge (k:=0) (by decide) (enough pn)).1
  have f := tiny_cost pn (k:=0) (by decide)
  linarith only [f,mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg (limit n))]

end Wide

end
end Shortest.Frequency
