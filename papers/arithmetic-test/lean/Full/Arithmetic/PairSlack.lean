import Arithmetic.MotionLower

/-! Integrated form of the resampling argument. A projected difference
between 0 and T cannot be explained by two nearly saturated columns
unless the actual columns are far from their projections. -/
namespace Arithmetic
open Finset
noncomputable section

variable {x y u v R D C : ℝ} {J T B L : ℕ} {f : Table} {g : ℕ → ℝ}

theorem close_or_opposite (x y R : ℝ) :
    |x-y| ≤ (R-|x|)+(R-|y|) ∨ 2*R-|x-y| = (R-|x|)+(R-|y|) ∨
      R < |x| ∨ R < |y| := by
  by_cases hx : R < |x|
  · exact .inr (.inr (.inl hx))
  by_cases hy : R < |y|
  · exact .inr (.inr (.inr hy))
  have hx' := abs_le.mp (le_of_not_gt hx)
  have hy' := abs_le.mp (le_of_not_gt hy)
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · left; rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_sub_le_iff]; constructor <;> linarith
  · right; left; rw [abs_of_nonneg (by linarith : 0 ≤ x-y),abs_of_nonneg hx,abs_of_nonpos hy]; ring
  · right; left; rw [abs_of_nonpos (by linarith : x-y ≤ 0),abs_of_nonpos hx,abs_of_nonneg hy]; ring
  · left; rw [abs_of_nonpos hx,abs_of_nonpos hy,abs_sub_le_iff]; constructor <;> linarith

theorem pair_slack (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : |u-v| ≤ R) :
    |u-v| ≤ (|x-u|+|y-v|) + ((R-|x|)+(R-|y|)) := by
  rcases close_or_opposite x y R with he|he|he|he
  · have h1 := abs_sub_le u x v
    rw [abs_sub_comm u x] at h1
    linarith [abs_sub_le x y v]
  · have h1 := abs_sub_le u v y
    rw [abs_sub_comm v y] at h1
    linarith [abs_sub_le x u y]
  · exact (not_lt_of_ge hx he).elim
  · exact (not_lt_of_ge hy he).elim

theorem pair_truncated (hx : |x| ≤ R) (hy : |y| ≤ R) (hu : |u-v| ≤ R)
    (hD : 0 ≤ D) (hC : 1 ≤ C) (hcap : |u-v| ≤ C*D) :
    |u-v| ≤ (|x-u|+|y-v|) + C * (min D (R-|x|)+min D (R-|y|)) := by
  have hx' := sub_nonneg.mpr hx
  have hy' := sub_nonneg.mpr hy
  have hp : 0 ≤ C := zero_le_one.trans hC
  have he := add_nonneg (abs_nonneg (x-u)) (abs_nonneg (y-v))
  by_cases ha : D ≤ R-|x|
  · rw [min_eq_left ha]
    exact hcap.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (le_min hD hy')) hp).trans (le_add_of_nonneg_left he))
  by_cases hb : D ≤ R-|y|
  · rw [min_eq_left hb]
    exact hcap.trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (le_min hD hx')) hp).trans (le_add_of_nonneg_left he))
  rw [min_eq_right (not_le.mp ha).le,min_eq_right (not_le.mp hb).le]
  exact (pair_slack hx hy hu).trans (add_le_add le_rfl (le_mul_of_one_le_left
    (add_nonneg hx' hy') hC))

theorem deficit_periodic (h : ∀ i, Function.Periodic (f i) J) (T B : ℕ) :
    Function.Periodic (deficit T B f) J :=
  fun i => by rw [deficit,deficit,column_periodic h T i]

theorem total_truncated (h : ∀ i, Function.Periodic (f i) J)
    (hf : TableBound T J f 1) (hg : Function.Periodic g J) (hj : 0 < J)
    (d B : ℕ) (hC : 1 ≤ C) (hu : ∀ j, |g j-g (j+d)| ≤ (T:ℝ))
    (hcap : ∀ j, |g j-g (j+d)| ≤ C * ((B:ℝ)/32)) :
    motion J d g ≤ 2*distance J (column T f) g +
      2*C*∑ j ∈ range J, deficit T B f j := by
  have hm := column_periodic h T
  have hv (j : ℕ) : |column T f j| ≤ T := by
    rw [← period_mod hm]
    exact hf.column _ (Nat.mod_lt _ hj)
  have hd := period_sum (distance_periodic hm hg) d
  have he := period_sum (deficit_periodic h T B) d
  have hp (j : ℕ) (_hj' : j ∈ range J) :
      |g j-g (j+d)| ≤ (|column T f j - g j| + |column T f (j+d)-g (j+d)|) +
        C*(deficit T B f j+deficit T B f (j+d)) :=
    pair_truncated (hv j) (hv (j+d)) (hu j) (by positivity) hC (hcap j)
  refine (sum_le_sum hp).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum,hd,he,distance]
  ring

end
end Arithmetic
