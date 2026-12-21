import Margin.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt

noncomputable section

open Finset

namespace Margin

/-- The leading exponent of the numerator in (40). -/
def top (x a : ℝ) := max (x/a) a

def rate (x a : ℝ) := min (top x a - x) (1-x)

def clip (x : ℝ) := if x < 1/64 then 1/8 else if 49/64 < x then 7/8 else Real.sqrt x

variable {x a : ℝ}

theorem middle_range (lo : 1/64 ≤ x) (hi : x ≤ 49/64) :
    1/8 ≤ Real.sqrt x ∧ Real.sqrt x ≤ 7/8 := by
  have sq := Real.sq_sqrt (by linarith : 0 ≤ x)
  have h := Real.sqrt_nonneg x
  constructor <;> nlinarith

theorem clip_range (x : ℝ) : 1/8 ≤ clip x ∧ clip x ≤ 7/8 := by
  unfold clip
  split
  · norm_num
  next hl =>
    split
    · norm_num
    next hu => exact middle_range (not_lt.mp hl) (not_lt.mp hu)

theorem low_top (h : x < 1/64) : top x (1/8) = 1/8 := by
  exact max_eq_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 1/8)).mpr (by linarith))

theorem middle_top (lo : 1/64 ≤ x) : top x (Real.sqrt x) = Real.sqrt x := by
  have hp : 0 < x := by linarith
  apply max_eq_right
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hp), ← sq, Real.sq_sqrt hp.le]

theorem high_top (h : 49/64 < x) : top x (7/8) = x / (7/8) := by
  exact max_eq_left ((le_div_iff₀ (by norm_num : (0 : ℝ) < 7/8)).mpr (by linarith))

theorem clip_minimizes (x : ℝ) (ha : 1/8 ≤ a) (hu : a ≤ 7/8) :
    top x (clip x) ≤ top x a := by
  have hp : 0 < a := by linarith
  unfold clip
  split
  next h => rw [low_top h]; exact ha.trans (le_max_right _ _)
  next hl =>
    split
    next h =>
      rw [high_top h]
      exact (div_le_div_of_nonneg_left (by linarith : 0 ≤ x) hp hu).trans (le_max_left _ _)
    next =>
      rw [middle_top (not_lt.mp hl)]
      rcases le_total (Real.sqrt x) a with he | he
      · exact he.trans (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hp]
      exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg x)).trans
        (by rw [← sq, Real.sq_sqrt (by linarith : 0 ≤ x)])

theorem rate_minimum (x : ℝ) (ha : 1/8 ≤ a) (hu : a ≤ 7/8) :
    rate x (clip x) ≤ rate x a :=
  min_le_min (sub_le_sub_right (clip_minimizes x ha hu) _) le_rfl

theorem rate_quarter (hx : 0 ≤ x) : rate x (clip x) ≤ 1/4 := by
  unfold rate clip
  split
  next h =>
    rw [low_top h]
    exact (min_le_left _ _).trans (by linarith)
  next hl =>
    split
    next hu => exact (min_le_right _ _).trans (by linarith)
    next =>
      rw [middle_top (not_lt.mp hl)]
      exact (min_le_left _ _).trans (by
        nlinarith only [sq_nonneg (Real.sqrt x - 1/2), Real.sq_sqrt hx])

theorem rate_sharp : rate (1/4) (clip (1/4)) = 1/4 := by
  have he : Real.sqrt (1/4) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [clip, rate, top, he]

end Margin
