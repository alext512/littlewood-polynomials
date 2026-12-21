import Arithmetic.EvenTime

/-! The symmetric average in §21 with the exact normalization 1/(2d). -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

def smooth (d : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  (∫ x in t-d..t+d, extend f x) / (2*d)

variable {f g : ℝ → ℝ} {a b C D d : ℝ}

theorem smooth_integral (d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    smooth d f t = (∫ u in -d..d, extend f (t+u)) / (2*d) := by
  rw [intervalIntegral.integral_comp_add_left,← sub_eq_add_neg]
  rfl

theorem smooth_even (d : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    smooth d f (-t) = smooth d f t := by
  rw [smooth,smooth,show -t-d = -(t+d) by ring, show -t+d = -(t-d) by ring,
    ← intervalIntegral.integral_comp_neg (a := t-d) (b := t+d)]
  simp only [extend_even]

theorem smooth_const (hd : 0 < d) (c t : ℝ) :
    smooth d (fun _ => c) t = c := by
  simp only [smooth,extend,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem Global.abs_int (hf : Global f C) (a b : ℝ) :
    |∫ t in a..b, f t| ≤ C * |b-a| := by
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x _ => by rw [Real.norm_eq_abs]; exact hf.bound _)

theorem OnUnit.smooth_bound (hf : OnUnit f C) (hd : 0 < d) (t : ℝ) :
    |smooth d f t| ≤ C := by
  rw [smooth,abs_div,abs_of_pos (by positivity : 0 < 2*d),div_le_iff₀ (by positivity)]
  simpa only [show t+d-(t-d) = 2*d by ring,abs_of_pos (by positivity : 0 < 2*d)]
    using hf.global.abs_int (t-d) (t+d)

theorem OnUnit.smooth_lip (hf : OnUnit f C) (hd : 0 < d) (x y : ℝ) :
    |smooth d f x - smooth d f y| ≤ (C/d)*|x-y| := by
  have hi := hf.global.integrable
  have hl := intervalIntegral.integral_add_adjacent_intervals (hi (x-d) (y-d)) (hi _ (y+d))
  have hr := intervalIntegral.integral_add_adjacent_intervals (hi (x-d) (x+d)) (hi _ (y+d))
  have he : (∫ t in x-d..x+d, extend f t) - (∫ t in y-d..y+d, extend f t) =
      (∫ t in x-d..y-d, extend f t) - (∫ t in x+d..y+d, extend f t) := by
    linarith only [hl,hr]
  rw [smooth,smooth,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*d),he,
    div_le_iff₀ (by positivity)]
  apply (abs_sub _ _).trans
  have h₁ := hf.global.abs_int (x-d) (y-d)
  have h₂ := hf.global.abs_int (x+d) (y+d)
  rw [sub_sub_sub_cancel_right,abs_sub_comm] at h₁
  rw [add_sub_add_right_eq_sub,abs_sub_comm] at h₂
  rw [show C/d*|x-y| * (2*d) = C*|x-y| + C*|x-y| by field_simp; ring]
  exact add_le_add h₁ h₂

theorem OnUnit.continuous_smooth (hf : OnUnit f C) (hd : 0 < d) : Continuous (smooth d f) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf.bound 0 (left_mem_Icc.mpr zero_le_one))
  apply LipschitzWith.continuous (K := ⟨C/d,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  exact hf.smooth_lip hd x y

theorem OnUnit.smooth_global (hf : OnUnit f C) (hd : 0 < d) : Global (smooth d f) C :=
  ⟨(hf.continuous_smooth hd).measurable,hf.smooth_bound hd⟩

theorem OnUnit.averaged (hf : OnUnit f C) (hd : 0 < d) : OnUnit (smooth d f) C :=
  ⟨(hf.continuous_smooth hd).measurable, fun x _ => hf.smooth_bound hd x⟩

end
end Arithmetic.ContinuousTime
