import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reflection at both ends of the unit interval, extended with period two. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

def fold (t : ℝ) : ℝ := 2 * |t/2 - round (t/2)|
def extend (f : ℝ → ℝ) (t : ℝ) := f (fold t)

theorem fold_mem (t : ℝ) : fold t ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold fold; positivity, by unfold fold; linarith [abs_sub_round (t/2)]⟩

theorem fold_self {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : fold t = t := by
  rcases ht.2.eq_or_lt with he|hu
  · rw [he,fold,one_div,round_two_inv,Int.cast_one]
    norm_num [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have hh : round (t/2) = 0 := round_eq_zero_iff.mpr ⟨by linarith [ht.1],by linarith⟩
  rw [fold,hh,Int.cast_zero,sub_zero,abs_of_nonneg (by linarith [ht.1] : 0 ≤ t/2)]
  ring

theorem periodic : Function.Periodic fold 2 := by
  intro t
  rw [fold,fold,show (t+2)/2 = t/2+1 by ring,round_add_one,Int.cast_add,Int.cast_one,add_sub_add_right_eq_sub]

theorem even (t : ℝ) : fold (-t) = fold t := by
  have aux (x : ℝ) : fold (-x) ≤ fold x := by
    have h := round_le (-x/2) (-round (x/2))
    rw [Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm (round (x/2):ℝ)] at h
    rw [fold,neg_div]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  exact le_antisymm (aux t) (by simpa using aux (-t))

theorem fold_lip (x y : ℝ) : |fold x - fold y| ≤ |x-y| := by
  have aux (a b : ℝ) : fold a - fold b ≤ |a-b| := by
    have h := (round_le (a/2) (round (b/2))).trans
      (abs_sub_le (a/2) (b/2) (round (b/2):ℝ))
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    unfold fold
    linarith
  exact abs_sub_le_iff.mpr ⟨aux x y,by rw [abs_sub_comm]; exact aux y x⟩

theorem continuous_fold : Continuous fold := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using fold_lip x y

structure OnUnit (f : ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ C

structure Global (f : ℝ → ℝ) (C : ℝ) : Prop where
  meas : Measurable f
  bound : ∀ t, |f t| ≤ C

variable {f g : ℝ → ℝ} {C D : ℝ}

theorem Global.integrable (hf : Global f C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff,uIoc]
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.bound x)

theorem Global.mul (hf : Global f C) (hg : Global g D) :
    Global (fun x => f x * g x) (C * D) :=
  ⟨hf.meas.mul hg.meas,fun t => by
    rw [abs_mul]
    exact mul_le_mul (hf.bound t) (hg.bound t) (abs_nonneg _) ((abs_nonneg _).trans (hf.bound t))⟩

theorem Global.shift (hf : Global f C) (u : ℝ) : Global (fun t => f (t+u)) C :=
  ⟨hf.meas.comp (measurable_id.add measurable_const), fun _ => hf.bound _⟩

theorem OnUnit.global (hf : OnUnit f C) : Global (extend f) C :=
  ⟨hf.meas.comp continuous_fold.measurable, fun t => hf.bound _ (fold_mem t)⟩

theorem OnUnit.integrable (hf : OnUnit f C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff,uIoc_of_le zero_le_one]
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => by
      rw [Real.norm_eq_abs]; exact hf.bound x ⟨hx.1.le,hx.2⟩)

theorem extend_even (f : ℝ → ℝ) (t : ℝ) : extend f (-t) = extend f t := by
  rw [extend,even,extend]

theorem extend_periodic (f : ℝ → ℝ) : Function.Periodic (extend f) 2 :=
  fun t => congrArg f (periodic t)

theorem extend_eq (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : extend f t = f t :=
  congrArg f (fold_self ht)

end
end Arithmetic.ContinuousTime
