import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The continuous illustration in §24. The value at an interior
jump belongs to the interval on its left. -/
namespace Arithmetic.Jumps
open MeasureTheory (volume)
open Set intervalIntegral
open scoped Interval
noncomputable section

def step (a t : ℝ) : ℝ := if a < t then 1 else 0
def ramp (d a t : ℝ) : ℝ := max 0 (min 1 ((t+d-a)/(2*d)))
def average (d : ℝ) (f : ℝ → ℝ) (t : ℝ) := (∫ x in t-d..t+d, f x)/(2*d)
def tent (d a t : ℝ) := 1 - |1 - 2*ramp d a t|

variable {a d t u v : ℝ}

theorem int_step (a u v : ℝ) : IntervalIntegrable (step a) volume u v := by
  apply Monotone.intervalIntegrable
  intro x y h
  unfold step
  split_ifs <;> norm_num
  linarith

theorem cont_ramp (d a : ℝ) : Continuous (ramp d a) := by
  unfold ramp
  fun_prop

theorem cont_tent (d a : ℝ) : Continuous (tent d a) :=
  continuous_const.sub ((continuous_const.sub (continuous_const.mul (cont_ramp _ _))).abs)

theorem agree {f g : ℝ → ℝ} (hu : u ≤ v) (he : ∀ t, u < t → t ≤ v → f t = g t) :
    (∫ x in u..v, f x) = ∫ x in u..v, g x := by
  apply integral_congr_ae
  rw [uIoc_of_le hu]
  exact Filter.Eventually.of_forall fun x hx => he _ hx.1 hx.2

theorem step_left (hu : u ≤ v) (hv : v ≤ a) : (∫ t in u..v, step a t) = 0 := by
  rw [agree (f := step a) (g := fun _ => 0) hu (fun t _ ht => if_neg (not_lt_of_ge (ht.trans hv)))]
  simp

theorem step_right (hu : u ≤ v) (ha : a ≤ u) : (∫ t in u..v, step a t) = v-u := by
  rw [agree (f := step a) (g := fun _ => 1) hu (fun t ht _ => if_pos (ha.trans_lt ht))]
  simp

theorem step_inside (hu : u ≤ a) (hv : a ≤ v) : (∫ t in u..v, step a t) = v-a := by
  rw [← integral_add_adjacent_intervals (int_step a u a) (int_step a a v),
    step_left hu le_rfl,step_right hv le_rfl,zero_add]

theorem ramp_left (hd : 0 < d) (ht : t ≤ a-d) : ramp d a t = 0 := by
  rw [ramp,max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_right (hd : 0 < d) (ht : a+d ≤ t) : ramp d a t = 1 := by
  rw [ramp,min_eq_left ((one_le_div (by positivity : 0 < 2*d)).mpr (by linarith)),
    max_eq_right zero_le_one]

theorem ramp_inside (hd : 0 < d) (hl : a-d ≤ t) (hu : t ≤ a+d) :
    ramp d a t = (t+d-a)/(2*d) := by
  rw [ramp,min_eq_right ((div_le_one (by positivity : 0 < 2*d)).mpr (by linarith)),
    max_eq_right (div_nonneg (by linarith) (by linarith))]

theorem average_step (hd : 0 < d) (a t : ℝ) : average d (step a) t = ramp d a t := by
  unfold average
  have he : t-d ≤ t+d := by linarith
  rcases le_total t (a-d) with h|h
  · rw [step_left he (by linarith),zero_div,ramp_left hd h]
  rcases le_total (a+d) t with h'|h'
  · rw [step_right he (by linarith),ramp_right hd h']
    exact (div_eq_one_iff_eq (by positivity)).mpr (by ring)
  · rw [step_inside (by linarith) (by linarith),ramp_inside hd h h']

end
end Arithmetic.Jumps
