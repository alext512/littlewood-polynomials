import Arithmetic.MeanApprox
import Arithmetic.EndpointLoss

/-! Quantitative form of (54) and the moment estimate for the actual
normalized Legendre family. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral Polynomial Legendre Filter
open scoped Interval
noncomputable section

def weight (i : ℕ) (x : ℝ) := eval x (L i)
def curvature (D : ℕ) := 2*((D:ℝ)+1)^5
def rate (D : ℕ) := 2 * slopeBound D + curvature D

variable {i D m : ℕ} {d : ℝ} {f : ℝ → ℝ}

theorem weight_cont (i : ℕ) : Continuous (weight i) := (L i).continuous

theorem unit_weight (hi : i ≤ D) : OnUnit (weight i) (bound D) :=
  ⟨(weight_cont i).measurable, fun _ hx => column_sup hi hx⟩

theorem derivative_lip (hi : i ≤ D) :
    Lip (fun x => eval x (derivative (L i))) (curvature D) := by
  intro x hx y hy
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => ((derivative (L i)).hasDerivAt z).differentiableAt) ?_ (convex_Icc 0 1) hy hx
  intro z hz
  rw [Polynomial.deriv,Real.norm_eq_abs]
  refine (L_second_bound i hz).trans ?_
  have he : (i:ℝ) ≤ D := by exact_mod_cast hi
  calc _
      ≤ bound D * (((D:ℝ)+1)*(D+1))^2 := by
        have := normFactor_pos i
        have := norm_le hi
        gcongr <;> linarith
    _ = _ := by unfold bound curvature; ring

theorem fifty_four (hi : i ≤ D) (hd : 0 < d) (hu : d < 1/2) :
    (∫ t in (0:ℝ)..1, |smooth d (weight i) t - weight i t|) ≤ rate D*d^2 :=
  integrated_error (weight_cont _) (fun x => (L i).hasDerivAt x)
    (column_lip hi) (by unfold slopeBound; positivity) (derivative_lip hi)
    (by unfold curvature; positivity) hd hu

def coefficient (f : ℝ → ℝ) (i : ℕ) := ∫ t in (0:ℝ)..1, f t * weight i t

theorem moment_cost (hf : OnUnit f 1) (hi : i ≤ D) (hd : 0 < d) (hu : d < 1/2) :
    |coefficient (smooth d f) i - coefficient f i| ≤ rate D*d^2 := by
  have hw := unit_weight hi
  have hc := hw.continuous_smooth hd
  rw [coefficient,coefficient,self_adjoint hf hw hd,
    ← intervalIntegral.integral_sub (hf.integrable.mul_continuousOn hc.continuousOn)
      (hf.integrable.mul_continuousOn (weight_cont i).continuousOn)]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine le_trans (intervalIntegral.integral_mono_on zero_le_one
    ((hf.integrable.mul_continuousOn hc.continuousOn).sub
      (hf.integrable.mul_continuousOn (weight_cont i).continuousOn)).abs
    ((hc.sub (weight_cont i)).abs.intervalIntegrable _ _) ?_) (fifty_four hi hd hu)
  intro x hx
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf.bound x hx)

theorem rate_bound (hm : 192 ≤ m) : rate (m^5) ≤ (m:ℝ)^26 := by
  have hh : (192:ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1:ℝ) ≤ (m:ℝ)^5 := one_le_pow₀ (by linarith)
  have he : ((m:ℝ)^5+1)^3 ≤ ((m:ℝ)^5+1)^5 :=
    pow_le_pow_right₀ (by linarith) (by decide)
  unfold rate slopeBound curvature
  rw [Nat.cast_pow]
  have hi := pow_le_pow_left₀ (by positivity) (show (m:ℝ)^5+1 ≤ 2*(m:ℝ)^5 by linarith) 5
  linarith only [he,hi,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (m:ℝ)^25)]

theorem rate_nonneg (D : ℕ) : 0 ≤ rate D := by unfold rate curvature slopeBound; positivity

theorem uniform_cost :
    ∀ᶠ m : ℕ in atTop, ∀ k i, k ≤ cap m → i ≤ k → ∀ d : ℝ, 0 < d → d < 1/2 →
      (∫ t in (0:ℝ)..1, |smooth d (weight i) t - weight i t|) ≤ scale m^52*d^2 ∧
      ∀ f, OnUnit f 1 → |coefficient (smooth d f) i - coefficient f i| ≤ scale m^52*d^2 := by
  filter_upwards [eventually_ge_atTop 192] with m hm
  intro k i hk hi d hd hu
  have hi' := hi.trans (hk.trans ((cap_size (by omega : 2 ≤ m)).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 5))))
  have he := mul_le_mul_of_nonneg_right ((rate_bound hm).trans (scale_double (by omega) 26)) (sq_nonneg d)
  exact ⟨(fifty_four hi' hd hu).trans he, fun _ hf => (moment_cost hf hi' hd hu).trans he⟩

end
end Arithmetic.ContinuousTime
