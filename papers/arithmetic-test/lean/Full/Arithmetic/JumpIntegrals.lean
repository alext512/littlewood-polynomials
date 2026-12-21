import Arithmetic.Jumps

/-! Exact area and signed moment contributed by one transition. -/
namespace Arithmetic.Jumps
open MeasureTheory (volume)
open Set intervalIntegral
open scoped Interval
noncomputable section

def shift (d a t : ℝ) := t*(ramp d a t-step a t)

variable {a d t u v : ℝ}

theorem int_shift (d a u v : ℝ) : IntervalIntegrable (shift d a) volume u v :=
  (((cont_ramp _ _).intervalIntegrable _ _).sub (int_step _ _ _)).continuousOn_mul
    (show Continuous (fun t : ℝ => t) from continuous_id).continuousOn

theorem localized (f : ℝ → ℝ) (hi : ∀ u v, IntervalIntegrable f volume u v)
    (hl : d ≤ a) (hr : a+d ≤ 1) (ha : ∀ t, t ≤ a-d → f t = 0)
    (hb : ∀ t, a+d ≤ t → f t = 0) :
    (∫ t in (0:ℝ)..1, f t) = (∫ t in a-d..a, f t) + ∫ t in a..a+d, f t := by
  have he : (∫ t in (0:ℝ)..a-d, f t) = 0 := by
    rw [agree (g := fun _ => 0) (sub_nonneg.mpr hl) (fun t _ ht => ha t ht),integral_zero]
  have hg : (∫ t in a+d..1, f t) = 0 := by
    rw [agree (g := fun _ => 0) hr (fun t ht _ => hb t ht.le),integral_zero]
  rw [← integral_add_adjacent_intervals (hi 0 (a-d)) (hi _ 1),
    ← integral_add_adjacent_intervals (hi (a-d) (a+d)) (hi _ 1),
    he,hg,zero_add,add_zero,integral_add_adjacent_intervals (hi _ _) (hi _ _)]

theorem affine (b c u v : ℝ) :
    (∫ t in u..v, b*t+c) = b*((v^2-u^2)/2)+(v-u)*c := by
  rw [integral_add (((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable u v).const_mul b)
    (intervalIntegrable_const c),integral_const_mul,integral_id,integral_const,smul_eq_mul]

theorem quadratic (b c u v : ℝ) :
    (∫ t in u..v, b*t^2+c*t) = b*((v^3-u^3)/3)+c*((v^2-u^2)/2) := by
  rw [integral_add ((((show Continuous (fun t : ℝ => t) from continuous_id).pow 2).intervalIntegrable u v).const_mul b)
    (((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable u v).const_mul c),integral_const_mul,integral_const_mul,
    integral_pow,integral_id]
  norm_num

theorem tent_left (hd : 0 < d) (hl : a-d ≤ t) (ht : t ≤ a) :
    tent d a t = d⁻¹*t+(d-a)/d := by
  have h : (t+d-a)/(2*d) ≤ 1/2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  rw [tent,ramp_inside hd hl (by linarith),abs_of_nonneg (by linarith)]
  field_simp
  ring

theorem tent_right (hd : 0 < d) (ht : a ≤ t) (hu : t ≤ a+d) :
    tent d a t = (-d⁻¹)*t+(d+a)/d := by
  have h : 1/2 ≤ (t+d-a)/(2*d) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [tent,ramp_inside hd (by linarith) hu,abs_of_nonpos (by linarith)]
  field_simp
  ring

theorem tent_integral (hd : 0 < d) (hl : d ≤ a) (hr : a+d ≤ 1) :
    (∫ t in (0:ℝ)..1, tent d a t) = d := by
  have h₀ (t : ℝ) (ht : t ≤ a-d) : tent d a t = 0 := by simp [tent,ramp_left hd ht]
  have h₁ (t : ℝ) (ht : a+d ≤ t) : tent d a t = 0 := by
    rw [tent,ramp_right hd ht]
    norm_num
  rw [localized _ (cont_tent d a).intervalIntegrable hl hr h₀ h₁,
    agree (f := tent d a) (g := fun t => d⁻¹*t+(d-a)/d) (show a-d ≤ a by linarith)
      (fun _ hx hy => tent_left hd hx.le hy),
    agree (f := tent d a) (g := fun t => (-d⁻¹)*t+(d+a)/d) (show a ≤ a+d by linarith)
      (fun _ hx hy => tent_right hd hx.le hy),affine,affine]
  field_simp
  ring

theorem shift_left (hd : 0 < d) (hl : a-d ≤ t) (ht : t ≤ a) :
    shift d a t = (2*d)⁻¹*t^2+((d-a)/(2*d))*t := by
  rw [shift,step,if_neg (not_lt_of_ge ht),ramp_inside hd hl (by linarith)]
  ring

theorem shift_right (hd : 0 < d) (ht : a < t) (hu : t ≤ a+d) :
    shift d a t = (2*d)⁻¹*t^2+((-d-a)/(2*d))*t := by
  rw [shift,step,if_pos ht,ramp_inside hd (by linarith) hu]
  field_simp
  ring

theorem shift_integral (hd : 0 < d) (hl : d ≤ a) (hr : a+d ≤ 1) :
    (∫ t in (0:ℝ)..1, shift d a t) = -d^2/6 := by
  have h₀ (t : ℝ) (ht : t ≤ a-d) : shift d a t = 0 := by
    simp [shift,ramp_left hd ht,step,show ¬a < t by linarith]
  have h₁ (t : ℝ) (ht : a+d ≤ t) : shift d a t = 0 := by
    simp [shift,ramp_right hd ht,step,show a < t by linarith]
  rw [localized _ (int_shift d a) hl hr h₀ h₁,
    agree (f := shift d a) (g := fun t => (2*d)⁻¹*t^2+((d-a)/(2*d))*t)
      (show a-d ≤ a by linarith) (fun _ hx hy => shift_left hd hx.le hy),
    agree (f := shift d a) (g := fun t => (2*d)⁻¹*t^2+((-d-a)/(2*d))*t)
      (show a ≤ a+d by linarith) (fun _ hx hy => shift_right hd hx hy),quadratic,quadratic]
  field_simp
  ring

end
end Arithmetic.Jumps
