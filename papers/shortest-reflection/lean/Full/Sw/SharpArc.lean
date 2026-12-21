import Sw.CubicMean

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem sin_product (s : ℝ) (hs : |s| ≤ 1) (t : ℝ) :
    |(Biased.centered s t).im| ≤ variance s*|t|^3/3 := by
  have v := var_nonneg hs
  have b (x : ℝ) : |variance s * sin (s*x) * sin x| ≤ variance s*x^2 := by
    have d : |sin (s*x)| ≤ |x| := (sine_upper _).trans
      (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
    rw [abs_mul,abs_mul,abs_of_nonneg v]
    calc
      _ ≤ variance s*|x| * |x| := by have := sine_upper x; gcongr
      _ = _ := by rw [mul_assoc,←sq,sq_abs]
  exact cube_error (f:=fun t => (Biased.centered s t).im) (by simp [Biased.centered,at_zero])
    (deriv_im s) b v t

theorem im_point {s : ℝ} (hs : |s| ≤ 1) (t : ℝ) :
    |(Biased.centered s (π*t)).im| ≤ 44*(prob s*(1-prob s)*|t|^3) := by
  have v := var_nonneg hs
  apply (sin_product s hs _).trans
  rw [abs_mul,abs_of_pos pi_pos,mul_pow]
  have z : π^3 ≤ (16/5:ℝ)^3 := pow_le_pow_left₀ pi_pos.le pi_short _
  have bill := mul_le_mul_of_nonneg_right z
    (by positivity : 0 ≤ variance s * |t|^3)
  have e : 0 ≤ variance s * |t|^3 := by positivity
  unfold variance at e bill ⊢
  unfold prob
  linarith only [e,bill]

theorem re_point {t s : ℝ} (hs : |s| ≤ 1) (e : |t| < exp (-21000)) :
    19/20 ≤ (Biased.centered s (π*t)).re := by
  apply le_trans _ (pointwise hs _).1
  have d : |π*t| ≤ 1/5 := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul pi_short (e.trans exp_small).le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have y := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at y
  have z : variance s ≤ 1 := sub_le_self _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right z (sq_nonneg (π*t))]

end Coins
end Criteria

end
end Shortest.Frequency
