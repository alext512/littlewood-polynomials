import Arithmetic.Adjoint
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! The exact conditional slack inequality (55) with no regularity
of the unsmoothed input beyond bounded measurability. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

def timeMean (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t
def deficit (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, 1 - |f t|

variable {f : ℝ → ℝ} {d x C : ℝ}

theorem OnUnit.mean_le (hf : OnUnit f C) : |timeMean f| ≤ C := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := f) (a := 0) (b := 1) (C := C) (fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs]
      exact hf.bound x ⟨hx.1.le,hx.2⟩)
  simpa only [timeMean,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using he

theorem OnUnit.deficit_eq (hf : OnUnit f C) :
    deficit f = 1 - (∫ t in (0:ℝ)..1, |f t|) := by
  rw [deficit,intervalIntegral.integral_sub (intervalIntegrable_const _) hf.integrable.abs,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]

theorem same_sign (hc : Continuous f) (hz : 0 ∉ f '' Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, |f t|) = |timeMean f| := by
  by_cases hh : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t
  · rw [timeMean,abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one hh)]
    refine intervalIntegral.integral_congr fun t ht => abs_of_nonneg (hh t ?_)
    rwa [uIcc_of_le zero_le_one] at ht
  push_neg at hh
  obtain ⟨a,ha,ha'⟩ := hh
  have hl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ 0 := by
    by_contra! h
    exact hz (isPreconnected_Icc.intermediate_value ha ht hc.continuousOn ⟨ha'.le,h.le⟩)
  have he : (∫ t in (0:ℝ)..1, |f t|) = ∫ t in (0:ℝ)..1, -f t := by
    refine intervalIntegral.integral_congr fun t ht => abs_of_nonpos (hl t ?_)
    rwa [uIcc_of_le zero_le_one] at ht
  have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun t => -f t)
    zero_le_one (fun t ht => neg_nonneg.mpr (hl t ht))
  rw [intervalIntegral.integral_neg] at h
  rw [he,intervalIntegral.integral_neg,timeMean,abs_of_nonpos (neg_nonneg.mp h)]

theorem zero_deficit (hf : OnUnit f 1) (hd : 0 < d) (hu : d < 1/2)
    (hx : x ∈ Icc (0:ℝ) 1) (hz : smooth d f x = 0) : d/4 ≤ deficit (smooth d f) := by
  obtain ⟨hl,hh⟩ := hx
  obtain ⟨a,ha,ha',ha₁,ha₂⟩ : ∃ a : ℝ, 0 ≤ a ∧ a+d/2 ≤ 1 ∧ a ≤ x ∧ x ≤ a+d/2 := by
    rcases le_total x (1/2) with h|h
    · exact ⟨x,hl,by linarith,le_rfl,by linarith⟩
    · exact ⟨x-d/2,by linarith,by linarith,by linarith,by linarith⟩
  let g (t : ℝ) := 1 - |smooth d f t|
  have hg (t : ℝ) : 0 ≤ g t := sub_nonneg.mpr (hf.smooth_bound hd t)
  have hc : Continuous g := continuous_const.sub (hf.continuous_smooth hd).abs
  have he (t : ℝ) (ht : t ∈ Icc a (a+d/2)) : 1/2 ≤ g t := by
    have hh := hf.smooth_lip hd t x
    rw [hz,sub_zero] at hh
    have hu : |t-x| ≤ d/2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [show (1:ℝ)/d*(d/2) = 1/2 by field_simp] at he
    exact le_sub_comm.mp (by simpa using (show |smooth d f t| ≤ 1 - 1/2 by linarith))
  have ha0 : a ≤ a+d/2 := by linarith
  refine le_trans ?_ (intervalIntegral.integral_mono_interval ha ha0 ha'
    (Filter.Eventually.of_forall hg) (hc.intervalIntegrable _ _))
  refine le_trans ?_ (intervalIntegral.integral_mono_on ha0 (intervalIntegrable_const (1/2))
    (hc.intervalIntegrable _ _) he)
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith

theorem fifty_five (hf : OnUnit f 1) (hd : 0 < d) (hu : d < 1/2) :
    (1/4) * min d (1-|timeMean f|) ≤ deficit (smooth d f) := by
  by_cases hz : 0 ∈ smooth d f '' Icc (0:ℝ) 1
  · obtain ⟨x,hx,hx'⟩ := hz
    linarith only [zero_deficit hf hd hu hx hx',min_le_left d (1-|timeMean f|)]
  rw [(hf.averaged hd).deficit_eq,same_sign (hf.continuous_smooth hd) hz,
    show timeMean (smooth d f) = timeMean f from preserve hf hd]
  linarith only [min_le_right d (1-|timeMean f|),hf.mean_le]

end
end Arithmetic.ContinuousTime
