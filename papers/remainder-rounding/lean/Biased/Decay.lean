import Biased.Shift
import Biased.Chord

namespace Biased
open Finset

/-! Decay outside the tested modes. -/

noncomputable section
open Real
variable {m k L : ℕ}

theorem square_factor (w x : ℝ) :
    ‖factor w x‖^2 = 1 - variance w * sin x^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,factor_re,factor_im,variance]
  linear_combination sin_sq_add_cos_sq x

theorem single_decay {w u : ℝ} (h : |w| ≤ 1) (b : |u| ≤ 1/2) :
    ‖factor w (π*u)‖ ≤ exp (-2*(variance w*u^2)) := by
  have t := sine_lower b
  have d : 4*u^2 ≤ sin (π*u)^2 := by
    have e := pow_le_pow_left₀ (by positivity) t 2
    rw [mul_pow,sq_abs,sq_abs] at e
    linarith
  have p := mul_le_mul_of_nonneg_left d (var_nonneg h)
  have f : ‖factor w (π*u)‖^2 ≤ exp (-2*(variance w*u^2))^2 := by
    rw [square_factor,← exp_nat_mul]
    push_cast
    linarith [add_one_le_exp (2*(-2*(variance w*u^2)))]
  exact le_of_sq_le_sq f (exp_pos _).le

theorem product_decay {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (h : Test A w g) (a : Mode k L) :
    ‖transform A w a‖ ≤ exp (-2*energy w (residual A g a)) := by
  rw [transform,norm_prod,energy,mul_sum,Real.exp_sum]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro j _
  rw [factor_shift (phaseRow A a j) (w j) (g a j),norm_mul,cis_norm,one_mul]
  exact single_decay (h.means j) (h.nearest a j)

theorem tail {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 0 < L) (h : Test A w g) (a : Mode k L)
    (b : k * log L < energy w (residual A g a)) :
    ‖transform A w a‖ ≤ ((L:ℝ)^k)⁻¹^2 := by
  have l : (0:ℝ) < L := by positivity
  refine (product_decay h a).trans ?_
  calc
    _ ≤ exp (-(2*(k*log L))) := exp_le_exp.mpr (by linarith)
    _ = _ := by rw [exp_neg,two_mul,exp_add,exp_nat_mul,exp_log l,mul_inv,← sq]

end

end Biased
