import Arithmetic.Fourier
import Mathlib.Data.Complex.ExponentialBounds

/-! A sharper cone estimate for the precise constants in Lemma 1.
The analytic input is Paper III's bound for a single centered sign. -/
namespace Arithmetic.LocalFourier
open Finset Biased Real
noncomputable section

theorem unit_exp {ι : Type} (z : ι → ℂ) (s : Finset ι) :
    ‖(∏ j ∈ s, (1 + z j)) - 1‖ + 1 ≤ exp (∑ j ∈ s, ‖z j‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,exp_add]
    let P := ∏ j ∈ s, (1 + z j)
    change ‖P-1‖ + 1 ≤ _ at ih
    have e : ‖P‖ ≤ ‖P-1‖ + 1 := by
      simpa only [sub_add_cancel,norm_one] using norm_add_le (P-1) (1:ℂ)
    change ‖(1+z i)*P-1‖ + 1 ≤ _
    rw [show (1+z i)*P-1 = z i * P + (P-1) by ring]
    calc
      _ ≤ ‖z i * P‖ + ‖P-1‖ + 1 := by gcongr; exact norm_add_le _ _
      _ ≤ ‖z i‖ * (‖P-1‖ + 1) + ‖P-1‖ + 1 := by rw [norm_mul]; gcongr
      _ = (‖z i‖ + 1) * (‖P-1‖ + 1) := by ring
      _ ≤ _ := mul_le_mul (add_one_le_exp _) ih (by positivity) (exp_pos _).le

theorem cone {ι : Type} [Fintype ι] (z : ι → ℂ)
    (h : ∀ j, 7/8 ≤ (z j).re) (b : ∑ j, |(z j).im| ≤ 1/2) :
    0 < (∏ j, z j).re := by
  have e : ∑ j, ‖adjustment (z j)‖ < log 2 := by
    calc
      _ ≤ ∑ j, 8/7 * |(z j).im| := by
        apply sum_le_sum
        intro j _
        have hp : 0 < (z j).re := by linarith [h j]
        rw [adjustment,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
          mul_one,abs_div,abs_of_pos hp,div_le_iff₀ hp]
        nlinarith [mul_le_mul_of_nonneg_left (h j) (abs_nonneg (z j).im)]
      _ < _ := by rw [← mul_sum]; linarith [log_two_gt_d9]
  have c := (unit_exp (fun j => adjustment (z j)) univ).trans_lt (exp_lt_exp.mpr e)
  rw [exp_log (by norm_num : (0:ℝ) < 2)] at c
  have t : ∏ j, z j = ∏ j, ((z j).re:ℂ) * (1 + adjustment (z j)) :=
    prod_congr rfl fun j _ => (Biased.normalize (z := z j) (by linarith [h j])).symm
  rw [t,prod_mul_distrib,← Complex.ofReal_prod,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_pos (prod_pos fun j _ => by linarith [h j])
  have d := Complex.abs_re_le_norm ((∏ j, (1 + adjustment (z j))) - 1)
  rw [Complex.sub_re,Complex.one_re] at d
  linarith [(abs_le.mp d).1]

variable {n : ℕ} {w u : Bias n} {B : ℝ}

theorem sharp_real {x y : ℝ} (hx : |x| ≤ 1) (hB : 1 ≤ B)
    (hy : |y| ≤ 1 / (64 * B)) : 7/8 ≤ (centered x (π*y)).re := by
  apply le_trans _ (pointwise hx _).1
  have h : |π*y| ≤ 1 / 4 := by
    rw [abs_mul,abs_of_pos pi_pos]
    have : |y| ≤ 1/16 :=
      hy.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    nlinarith [mul_le_mul pi_le_four this (abs_nonneg y) (by norm_num)]
  have he := mul_le_of_le_one_left (sq_nonneg (π*y)) (sub_le_self 1 (sq_nonneg x))
  unfold variance
  nlinarith [abs_le.mp h]

theorem sharp_cube (hw : bounded w) (hB : 1 ≤ B)
    (hu : ∀ j, |u j| ≤ 1 / (64 * B)) (he : energy w u ≤ B/2) :
    cubic w u ≤ 1/128 := by
  have hp : 0 < B := by linarith
  calc
    _ ≤ ∑ j, variance (w j) * (u j)^2 * (1 / (64 * B)) := by
      apply sum_le_sum
      intro j _
      rw [show (3:ℕ) = 2+1 by decide,pow_succ,sq_abs]
      calc
        _ ≤ variance (w j) * 1 * ((u j)^2 * (1/(64*B))) := by
          have := var_nonneg (hw j)
          gcongr
          · exact hw j
          · exact hu j
        _ = _ := by ring
    _ = energy w u * (1 / (64 * B)) := by rw [← sum_mul,energy]
    _ ≤ B/2 * (1/(64*B)) := by gcongr
    _ = _ := by field_simp; ring

theorem sharp_positive (hw : bounded w) (hB : 1 ≤ B)
    (hu : ∀ j, |u j| ≤ 1 / (64 * B)) (he : energy w u ≤ B/2) :
    0 < (∏ j, centered (w j) (π*u j)).re := by
  apply cone _ (fun j => sharp_real (hw j) hB (hu j))
  refine (sum_le_sum fun j _ => arc_imag (hw j) (u j)).trans ?_
  rw [← mul_sum]
  change 64 * cubic w u ≤ _
  linarith [sharp_cube hw hB hu he]

end
end Arithmetic.LocalFourier
