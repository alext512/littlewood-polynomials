import Biased.Angles
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue

namespace Biased
open Finset

/-! Derivatives of real sine and cosine obtained from the complex exponential.
A symmetric interval gives a common estimate for both signs of x. -/

noncomputable section
open Real
open Complex (I)

theorem cos_deriv (x : ℝ) : HasDerivAt Real.cos (-Real.sin x) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (z*I)) (Complex.exp (x*I) * I) (x:ℂ) := by
    simpa using ((hasDerivAt_id' (x:ℂ)).mul_const I).cexp
  simpa using h.real_of_complex

theorem sin_deriv (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (z*I) * -I)
      (Complex.exp (x*I) * I * -I) (x:ℂ) := by
    simpa using (((hasDerivAt_id' (x:ℂ)).mul_const I).cexp).mul_const (-I)
  simpa [mul_assoc] using h.real_of_complex

theorem segment_bound {f d : ℝ → ℝ} (h : ∀ t, HasDerivAt f (d t) t)
    {x B : ℝ} (b : ∀ t, |t| ≤ |x| → |d t| ≤ B) :
    |f x - f 0| ≤ B * |x| := by
  have m : (0:ℝ) ∈ Set.Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have l : x ∈ Set.Icc (-|x|) |x| := abs_le.mp le_rfl
  have t := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := d) (C := B)
    (fun z _ => (h z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact b z (abs_le.mpr hz))
    (convex_Icc _ _) m l
  simpa [Real.norm_eq_abs] using t

theorem sine_upper (x : ℝ) : |Real.sin x| ≤ |x| := by
  simpa using segment_bound sin_deriv (x := x) (B := 1) (fun t _ => Real.abs_cos_le_one t)

end

end Biased
