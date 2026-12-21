import Arithmetic.JumpIntegrals

/-! The four-interval example of §24. Integrate the actual average
on the extended input, including at the ends. -/
namespace Arithmetic.Jumps
open MeasureTheory (volume)
open Set intervalIntegral
open scoped Interval
noncomputable section

def signal (t : ℝ) := 1 - 2*step (1/4) t + 2*step (1/2) t - 2*step (3/4) t

variable {a d t : ℝ}

theorem first (ht : t ≤ 1/4) : signal t = 1 := by
  simp only [signal,step,not_lt.mpr ht,show ¬1/2 < t by linarith,show ¬3/4 < t by linarith,if_true,if_false]
  norm_num

theorem second (ht : 1/4 < t) (hu : t ≤ 1/2) : signal t = -1 := by
  simp only [signal,step,ht,not_lt.mpr hu,show ¬3/4 < t by linarith,if_true,if_false]
  norm_num

theorem third (ht : 1/2 < t) (hu : t ≤ 3/4) : signal t = 1 := by
  simp only [signal,step,ht,not_lt.mpr hu,show 1/4 < t by linarith,if_true,if_false]
  norm_num

theorem fourth (ht : 3/4 < t) : signal t = -1 := by
  simp only [signal,step,ht,show 1/4 < t by linarith,show 1/2 < t by linarith,if_true,if_false]
  norm_num

theorem even_ends (hu : d < 1/8) (ht : 0 ≤ t) (ht' : t ≤ d) :
    signal (-t) = signal t ∧ signal (1+t) = signal (1-t) := by
  rw [first (show -t ≤ 1/4 by linarith),first (show t ≤ 1/4 by linarith),
    fourth (show 3/4 < 1+t by linarith),fourth (show 3/4 < 1-t by linarith)]
  exact ⟨rfl,rfl⟩

theorem absolute (t : ℝ) : |signal t| = 1 := by
  rcases le_or_gt t (1/4) with h|h
  · rw [first h,abs_one]
  rcases le_or_gt t (1/2) with h'|h'
  · rw [second h h',abs_neg,abs_one]
  rcases le_or_gt t (3/4) with h''|h''
  · rw [third h' h'',abs_one]
  · rw [fourth h'',abs_neg,abs_one]

theorem int_signal (u v : ℝ) : IntervalIntegrable signal volume u v :=
  (((intervalIntegrable_const 1).sub ((int_step _ _ _).const_mul 2)).add
    ((int_step _ _ _).const_mul 2)).sub ((int_step _ _ _).const_mul 2)

theorem signal_integral (u v : ℝ) :
    (∫ t in u..v, signal t) = v-u - 2*(∫ t in u..v, step (1/4) t)
      + 2*(∫ t in u..v, step (1/2) t) - 2*(∫ t in u..v, step (3/4) t) := by
  have ha := (int_step (1/4) u v).const_mul 2
  have hb := (int_step (1/2) u v).const_mul 2
  have hc := (int_step (3/4) u v).const_mul 2
  have he := (intervalIntegrable_const 1).sub ha
  unfold signal
  rw [integral_sub (he.add hb) hc,integral_add he hb,integral_sub _ ha,
    integral_const,smul_eq_mul,mul_one,integral_const_mul,integral_const_mul,integral_const_mul]
  exact intervalIntegrable_const _

theorem initial :
    (∫ t in (0:ℝ)..1, signal t) = 0 ∧ (∫ t in (0:ℝ)..1, 1-|signal t|) = 0 := by
  rw [signal_integral,step_inside (a := 1/4) (by norm_num) (by norm_num),
    step_inside (a := 1/2) (by norm_num) (by norm_num),
    step_inside (a := 3/4) (by norm_num) (by norm_num)]
  norm_num [absolute]

theorem smoothed (hd : 0 < d) (t : ℝ) :
    average d signal t = 1 - 2*ramp d (1/4) t + 2*ramp d (1/2) t - 2*ramp d (3/4) t := by
  rw [← average_step hd,← average_step hd,← average_step hd]
  unfold average
  rw [signal_integral]
  field_simp
  ring

theorem cont_smoothed (hd : 0 < d) : Continuous (average d signal) := by
  simp_rw [show average d signal = _ from funext (smoothed hd)]
  exact (((continuous_const.sub (continuous_const.mul (cont_ramp _ _))).add
    (continuous_const.mul (cont_ramp _ _))).sub (continuous_const.mul (cont_ramp _ _)))

theorem deficit (hd : 0 < d) (hu : d < 1/8) (t : ℝ) :
    1-|average d signal t| = tent d (1/4) t + tent d (1/2) t + tent d (3/4) t := by
  rw [smoothed hd]
  unfold tent
  rcases le_total t (1/4+d) with h|h
  · rw [ramp_left hd (show t ≤ 1/2-d by linarith),ramp_left hd (show t ≤ 3/4-d by linarith)]
    simp
  rw [ramp_right hd h]
  rcases le_total t (1/2+d) with h'|h'
  · rw [ramp_left hd (show t ≤ 3/4-d by linarith),
      show 1-2*1+2*ramp d (1/2) t-2*0 = -(1-2*ramp d (1/2) t) by ring,abs_neg]
    norm_num
  · rw [ramp_right hd h']
    norm_num

theorem area (hd : 0 < d) (hu : d < 1/8) :
    (∫ t in (0:ℝ)..1, 1-|average d signal t|) = 3*d := by
  have ha := (cont_tent d (1/4)).intervalIntegrable (μ := volume) 0 1
  have hb := (cont_tent d (1/2)).intervalIntegrable (μ := volume) 0 1
  have hc := (cont_tent d (3/4)).intervalIntegrable (μ := volume) 0 1
  simp_rw [deficit hd hu]
  rw [integral_add (ha.add hb) hc,integral_add ha hb,
    tent_integral hd (a := 1/4) (by linarith) (by linarith),
    tent_integral hd (a := 1/2) (by linarith) (by linarith),
    tent_integral hd (a := 3/4) (by linarith) (by linarith)]
  ring

theorem moment (hd : 0 < d) (hu : d < 1/8) :
    (∫ t in (0:ℝ)..1, t*average d signal t) - (∫ t in (0:ℝ)..1, t*signal t) = d^2/3 := by
  have ha := (int_shift d (1/4) 0 1).const_mul 2
  have hb := (int_shift d (1/2) 0 1).const_mul 2
  have hc := (int_shift d (3/4) 0 1).const_mul 2
  have hx : Continuous (fun t : ℝ => t) := continuous_id
  have hs := ((cont_smoothed hd).intervalIntegrable (μ := volume) 0 1).continuousOn_mul
    hx.continuousOn
  have ht := (int_signal 0 1).continuousOn_mul hx.continuousOn
  have he (t : ℝ) : t*average d signal t-t*signal t =
      2*shift d (1/2) t-2*shift d (1/4) t-2*shift d (3/4) t := by
    rw [smoothed hd,signal,shift,shift,shift]
    ring
  rw [← integral_sub hs ht]
  simp_rw [he]
  rw [integral_sub (hb.sub ha) hc,integral_sub hb ha,
    integral_const_mul,integral_const_mul,integral_const_mul,
    shift_integral hd (a := 1/4) (by linarith) (by linarith),
    shift_integral hd (a := 1/2) (by linarith) (by linarith),
    shift_integral hd (a := 3/4) (by linarith) (by linarith)]
  ring

theorem example_integrals (hd : 0 < d) (hu : d < 1/8) :
    (∫ t in (0:ℝ)..1, signal t) = 0 ∧ (∫ t in (0:ℝ)..1, 1-|signal t|) = 0 ∧
    (∫ t in (0:ℝ)..1, 1-|average d signal t|) = 3*d ∧
    (∫ t in (0:ℝ)..1, t*average d signal t) - (∫ t in (0:ℝ)..1, t*signal t) = d^2/3 :=
  ⟨initial.1,initial.2,area hd hu,moment hd hu⟩

end
end Arithmetic.Jumps
