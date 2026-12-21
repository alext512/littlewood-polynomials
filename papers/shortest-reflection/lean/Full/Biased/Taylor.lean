import Biased.Rotation

namespace Biased
open Finset

/-! The two real inequalities in (4), with no division by a variance or bias. -/

noncomputable section
open Real
variable {w : ℝ}

theorem re_error (h : |w| ≤ 1) (x : ℝ) :
    |(centered w x).re - 1| ≤ variance w*x^2 := by
  have v := var_nonneg h
  have b (t : ℝ) (ht : |t| ≤ |x|) :
      |-(variance w * cos (w*t) * sin t)| ≤ variance w * |x| := by
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg v]
    calc
      _ ≤ variance w*1*|x| := by
        have a := abs_cos_le_one (w*t)
        have c := (sine_upper t).trans ht
        gcongr
      _ = _ := by ring
  have t := segment_bound (deriv_re w) b
  rw [show (centered w 0).re = 1 by simp [centered,at_zero],mul_assoc,← sq,sq_abs] at t
  exact t

theorem im_error (h : |w| ≤ 1) (x : ℝ) :
    |(centered w x).im| ≤ variance w * |w| * |x|^3 := by
  have v := var_nonneg h
  have b (t : ℝ) (ht : |t| ≤ |x|) :
      |variance w * sin (w*t) * sin t| ≤ variance w*(|w| * |x|)*|x| := by
    rw [abs_mul,abs_mul,abs_of_nonneg v]
    have a : |sin (w*t)| ≤ |w| * |x| := by
      refine (sine_upper _).trans ?_
      rw [abs_mul]
      gcongr
    have c := (sine_upper t).trans ht
    gcongr
  have t := segment_bound (deriv_im w) b
  rw [show (centered w 0).im = 0 by simp [centered,at_zero],sub_zero] at t
  exact t.trans_eq (by ring)

theorem pointwise (h : |w| ≤ 1) (x : ℝ) :
    1-variance w*x^2 ≤ (centered w x).re ∧
    |(centered w x).im| ≤ variance w * |w| * |x|^3 := by
  have p := (abs_le.mp (re_error h x)).1
  exact ⟨by linarith,im_error h x⟩

end

end Biased
