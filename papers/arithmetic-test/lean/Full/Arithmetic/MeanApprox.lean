import Arithmetic.MeanDeficit
import Arithmetic.SecondDerivative
import Arithmetic.ColumnProducts
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Quadratic accuracy of the symmetric mean away from the boundary
and linear accuracy at either endpoint. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral Polynomial
open scoped Interval
noncomputable section

variable {f g : ℝ → ℝ} {a b C D d t u : ℝ}

theorem mean_error (hf : Continuous f) (hd : 0 < d)
    (he : ∀ u ∈ Icc (-d) d, |extend f (t+u) - (f t + a*u)| ≤ C) :
    |smooth d f t - f t| ≤ C := by
  let G (u : ℝ) := f t + a*u
  have hc : Continuous (fun u => extend f (t+u)) :=
    (hf.comp continuous_fold).comp (continuous_const.add continuous_id)
  have hg : Continuous G := continuous_const.add (continuous_const.mul continuous_id)
  have hi : (∫ u in -d..d, G u) = (2*d)*f t := by
    unfold G
    rw [intervalIntegral.integral_add (intervalIntegrable_const _) (by
        exact (continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
      integral_id,smul_eq_mul]
    ring
  have hhi : -d ≤ d := by linarith
  rw [smooth_integral,div_sub' (by positivity : 2*d ≠ 0),← hi,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    abs_div,abs_of_pos (by positivity : 0 < 2*d),div_le_iff₀ (by positivity)]
  have he' := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => extend f (t+u) - G u) (C := C) (a := -d) (b := d)
    (fun u hu => by
      rw [uIoc_of_le hhi] at hu
      rw [Real.norm_eq_abs]
      exact he _ ⟨hu.1.le,hu.2⟩)
  rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hhi),show d - -d = 2*d by ring] at he'

theorem edge_error (hf : Continuous f) (hl : Legendre.Lip f C) (hc : 0 ≤ C)
    (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1) :
    |smooth d f t - f t| ≤ C*d := by
  apply mean_error (a := 0) hf hd
  intro u hu
  rw [zero_mul,add_zero,extend]
  apply (hl _ (fold_mem _) _ ht).trans
  have he := fold_lip (t+u) t
  rw [fold_self ht,add_sub_cancel_left] at he
  exact mul_le_mul_of_nonneg_left (he.trans (abs_le.mpr hu)) hc

theorem between_slope (hf : Continuous f) (hg : ∀ x, HasDerivAt f (g x) x) (t u : ℝ) :
    ∃ c ∈ uIcc t (t+u), f (t+u) - f t = g c * u := by
  rcases lt_trichotomy 0 u with h|rfl|h
  · have hh : t < t+u := by linarith
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hh hf.continuousOn fun x _ => hg x
    rw [uIcc_of_le hh.le]
    rw [add_sub_cancel_left,eq_div_iff h.ne'] at he
    exact ⟨c,Ioo_subset_Icc_self hc,he.symm⟩
  · exact ⟨t,left_mem_uIcc,by simp⟩
  · have hh : t+u < t := by linarith
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hh hf.continuousOn fun x _ => hg x
    rw [uIcc_of_ge hh.le]
    rw [eq_div_iff (sub_pos.mpr hh).ne'] at he
    exact ⟨c,Ioo_subset_Icc_self hc,by linarith only [he]⟩

theorem interior_error (hf : Continuous f) (hg : ∀ x, HasDerivAt f (g x) x)
    (hl : Legendre.Lip g D) (hc : 0 ≤ D) (hd : 0 < d) (ht : t ∈ Icc d (1-d)) :
    |smooth d f t - f t| ≤ D*d^2 := by
  apply mean_error (a := g t) hf hd
  intro u hu
  obtain ⟨hl₁,hl₂⟩ := ht
  obtain ⟨hu₁,hu₂⟩ := hu
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu' : t+u ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨c,hc',he⟩ := between_slope hf hg t u
  have hcx : |c-t| ≤ d := by
    rcases mem_uIcc.mp hc' with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcy : c ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hcx
    exact ⟨by linarith,by linarith⟩
  rw [extend_eq _ hu',← sub_sub,he,← sub_mul,abs_mul,sq,← mul_assoc]
  exact mul_le_mul ((hl _ hcy _ ht').trans (mul_le_mul_of_nonneg_left hcx hc))
    (abs_le.mpr ⟨hu₁,hu₂⟩) (abs_nonneg _) (by positivity)

theorem integrated_error (hf : Continuous f) (hg : ∀ x, HasDerivAt f (g x) x)
    (hl : Legendre.Lip f C) (hc : 0 ≤ C) (hD : Legendre.Lip g D) (hD' : 0 ≤ D)
    (hd : 0 < d) (hu : d < 1/2) :
    (∫ t in (0:ℝ)..1, |smooth d f t - f t|) ≤ (2*C+D)*d^2 := by
  let F (t : ℝ) := |smooth d f t - f t|
  have hf' : OnUnit f (C + |f 0|) := by
    refine ⟨hf.measurable, fun x hx => ?_⟩
    have hh := hl x hx 0 (left_mem_Icc.mpr zero_le_one)
    rw [sub_zero,abs_of_nonneg hx.1] at hh
    linarith only [abs_sub_abs_le_abs_sub (f x) (f 0),hh,mul_le_mul_of_nonneg_left hx.2 hc]
  have he : Continuous F := ((hf'.continuous_smooth hd).sub hf).abs
  have hdd : d ≤ 1-d := by linarith
  have hedge (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : b-a=d) :
      (∫ t in a..b, F t) ≤ C*d^2 := by
    refine (intervalIntegral.integral_mono_on (by linarith : a ≤ b) (he.intervalIntegrable _ _)
      (intervalIntegrable_const (C*d)) (fun t ht => edge_error hf hl hc hd
        ⟨ha.trans ht.1,ht.2.trans hb⟩)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,hab]
    exact le_of_eq (by ring)
  have hint : (∫ t in d..1-d, F t) ≤ D*d^2 := by
    refine (intervalIntegral.integral_mono_on hdd (he.intervalIntegrable _ _)
      (intervalIntegrable_const (D*d^2)) (fun _ ht => interior_error hf hg hD hD' hd ht)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  change (∫ t in (0:ℝ)..1, F t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable 0 d) (he.intervalIntegrable _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (he.intervalIntegrable d (1-d)) (he.intervalIntegrable _ 1)]
  linarith only [hint,hedge 0 d le_rfl (by linarith) (by ring),
    hedge (1-d) 1 (by linarith) le_rfl (by ring)]

end
end Arithmetic.ContinuousTime
