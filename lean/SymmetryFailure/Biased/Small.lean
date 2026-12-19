import Biased.Cone

namespace Biased
open Finset

/-! Each normalized imaginary part is controlled by twice the
original error. The real part of the full product stays positive. -/

noncomputable section
open Complex (I)

def adjustment (z : ℂ) : ℂ := ↑(z.im / z.re) * I

theorem adjust_size {z : ℂ} (h : 1/2 ≤ z.re) :
    ‖adjustment z‖ ≤ 2*|z.im| := by
  have hp : 0 < z.re := by linarith
  rw [adjustment,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    mul_one,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg z.im)]

theorem normalize {z : ℂ} (h : 1/2 ≤ z.re) :
    (z.re:ℂ) * (1 + adjustment z) = z := by
  have hp : z.re ≠ 0 := by linarith
  apply Complex.ext
  · simp [adjustment]
  · simp [adjustment]
    field_simp

theorem real_lower {ι : Type} [Fintype ι] (z : ι → ℂ)
    (h : ∀ j, 1/2 ≤ (z j).re) (b : ∑ j, |(z j).im| ≤ 1/8) :
    (∏ j, (z j).re)/2 ≤ (∏ j, z j).re := by
  have e : ∑ j, ‖adjustment (z j)‖ ≤ 1/4 :=
    calc
      _ ≤ ∑ j, 2 * |(z j).im| := sum_le_sum (fun j _ => adjust_size (h j))
      _ ≤ _ := by rw [← mul_sum]; linarith
  have c := unit_real (fun j => adjustment (z j)) e
  have d : 0 ≤ ∏ j, (z j).re := prod_nonneg (fun j _ => by linarith [h j])
  have t : ∏ j, z j = ∏ j, ((z j).re:ℂ) * (1 + adjustment (z j)) :=
    prod_congr rfl fun j _ => (normalize (h j)).symm
  rw [t,prod_mul_distrib,← Complex.ofReal_prod,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left c d

theorem real_positive {ι : Type} [Fintype ι] (z : ι → ℂ)
    (h : ∀ j, 1/2 ≤ (z j).re) (b : ∑ j, |(z j).im| ≤ 1/8) :
    0 < (∏ j, z j).re := by
  have d : 0 < ∏ j, (z j).re := prod_pos (fun j _ => by linarith [h j])
  exact lt_of_lt_of_le (half_pos d) (real_lower z h b)

end

end Biased
