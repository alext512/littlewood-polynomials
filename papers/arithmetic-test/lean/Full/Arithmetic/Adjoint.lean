import Arithmetic.MovingMean

/-! Self-adjointness of the reflected convolution on [0,1]. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

variable {f g : ℝ → ℝ} {a b C D d : ℝ}

theorem even_int (hf : Global f C) (he : ∀ t, f (-t) = f t) :
    (∫ x in (-1:ℝ)..1, f x) = 2 * ∫ x in (0:ℝ)..1, f x := by
  have hh := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  simp only [he,neg_zero] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.integrable (-1) 0) (hf.integrable _ 1),← hh,two_mul]

theorem swap_shift (f g : ℝ → ℝ) (u : ℝ) :
    (∫ x in (-1:ℝ)..1, extend f (x+u)*extend g x) =
    ∫ x in (-1:ℝ)..1, extend g (x+u)*extend f x := by
  let F (t : ℝ) := extend g (t+u)*extend f t
  have hp : Function.Periodic F 2 := by
    intro x
    unfold F
    rw [add_right_comm,extend_periodic g,extend_periodic f]
  have he (x : ℝ) : extend f (x+u)*extend g x = F (-u-x) := by
    unfold F
    rw [show -u-x+u = -x by ring, show -u-x = -(x+u) by ring,extend_even,extend_even,mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_comp_sub_left F (-u)]
  have hh := hp.intervalIntegral_add_eq (-u-1) (-1)
  rw [show -u-1+2 = -u- -1 by ring,show (-1:ℝ)+2=1 by norm_num] at hh
  exact hh

theorem swap_intervals {F : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ x y, |F x y| ≤ C)
    (hx : a ≤ b) (hy : -d ≤ d) :
    (∫ x in a..b, ∫ y in -d..d, F x y) = ∫ y in -d..d, ∫ x in a..b, F x y := by
  simp only [intervalIntegral.integral_of_le hx,intervalIntegral.integral_of_le hy]
  exact MeasureTheory.integral_integral_swap ((integrable_const C).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _ _))

theorem adjoint_half (hf : OnUnit f C) (hg : OnUnit g D) (hd : 0 < d) :
    2 * (∫ x in (0:ℝ)..1, smooth d f x * g x) =
      (∫ u in -d..d, ∫ x in (-1:ℝ)..1, extend f (x+u)*extend g x)/(2*d) := by
  let F (x u : ℝ) := extend f (x+u)*extend g x
  have he : Measurable (Function.uncurry F) :=
    (hf.global.meas.comp (measurable_fst.add measurable_snd)).mul
      (hg.global.meas.comp measurable_fst)
  have hu (x u : ℝ) : |F x u| ≤ C * D := ((hf.global.shift u).mul hg.global).bound x
  have hs := swap_intervals he hu (by norm_num : (-1:ℝ) ≤ 1) (by linarith : -d ≤ d)
  have hi : (∫ x in (0:ℝ)..1, smooth d f x * g x) =
      ∫ x in (0:ℝ)..1, smooth d f x * extend g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [extend_eq _ hx]
  have hev (x : ℝ) : smooth d f (-x) * extend g (-x) = smooth d f x * extend g x := by
    rw [smooth_even,extend_even]
  rw [hi,← even_int ((hf.smooth_global hd).mul hg.global) hev,← hs,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold F
  rw [intervalIntegral.integral_mul_const,smooth_integral,div_mul_eq_mul_div]

theorem self_adjoint (hf : OnUnit f C) (hg : OnUnit g D) (hd : 0 < d) :
    (∫ x in (0:ℝ)..1, smooth d f x * g x) = ∫ x in (0:ℝ)..1, f x * smooth d g x := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  simp_rw [mul_comm (f _) (smooth d g _)]
  rw [adjoint_half hf hg hd,adjoint_half hg hf hd]
  exact congrArg (· / (2*d)) (intervalIntegral.integral_congr fun x _ => swap_shift f g x)

theorem preserve (hf : OnUnit f C) (hd : 0 < d) :
    (∫ x in (0:ℝ)..1, smooth d f x) = ∫ x in (0:ℝ)..1, f x := by
  have hc : OnUnit (fun _ => 1) 1 := ⟨measurable_const,fun _ _ => by simp⟩
  simpa only [smooth_const hd,mul_one] using self_adjoint hf hc hd

end
end Arithmetic.ContinuousTime
