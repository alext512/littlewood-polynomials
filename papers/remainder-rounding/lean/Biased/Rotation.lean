import Biased.Inversion
import Biased.Oscillator

namespace Biased
open Finset

/-! Remove the linear phase. Differentiating the components yields
a variance factor that remains valid also for deterministic signs. -/

noncomputable section
open Real

def centered (w x : ℝ) : ℂ := cis (-(w*x)) * factor w x

theorem centered_re (w x : ℝ) :
    (centered w x).re = cos (w*x)*cos x + w*sin (w*x)*sin x := by
  simp [centered,Complex.mul_re,factor_re,factor_im]
  ring

theorem centered_im (w x : ℝ) :
    (centered w x).im = w*cos (w*x)*sin x - sin (w*x)*cos x := by
  simp [centered,Complex.mul_im,factor_re,factor_im]
  ring

theorem cosine_scaled (w x : ℝ) :
    HasDerivAt (fun t => cos (w*t)) (-sin (w*x)*w) x := by
  simpa [Function.comp_def] using
    (cos_deriv (w*x)).comp x ((hasDerivAt_id' x).const_mul w)

theorem sine_scaled (w x : ℝ) :
    HasDerivAt (fun t => sin (w*t)) (cos (w*x)*w) x := by
  simpa [Function.comp_def] using
    (sin_deriv (w*x)).comp x ((hasDerivAt_id' x).const_mul w)

theorem deriv_re (w x : ℝ) : HasDerivAt (fun t => (centered w t).re)
    (-(variance w * cos (w*x) * sin x)) x := by
  simp only [centered_re]
  have d := ((cosine_scaled w x).mul (cos_deriv x)).add
    (((sine_scaled w x).const_mul w).mul (sin_deriv x))
  convert d using 1
  unfold variance
  ring

theorem deriv_im (w x : ℝ) : HasDerivAt (fun t => (centered w t).im)
    (variance w * sin (w*x) * sin x) x := by
  simp only [centered_im]
  have d := (((cosine_scaled w x).const_mul w).mul (sin_deriv x)).sub
    ((sine_scaled w x).mul (cos_deriv x))
  convert d using 1
  unfold variance
  ring

end

end Biased
