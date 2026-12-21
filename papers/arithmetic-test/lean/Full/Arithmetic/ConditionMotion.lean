import Arithmetic.ConditionLoss

/-! Projections commute and contract the mean absolute distance. This
also bounds the effect of replacing one prime coordinate of a projection. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

variable {J L M : ℕ} {u v : ℕ → ℝ}

theorem project_comm (J L M : ℕ) (u : ℕ → ℝ) :
    projectRow J L (projectRow J M u) = projectRow J M (projectRow J L u) := by
  funext r
  have he := mean_comm J J (fun i j => u (r+i*L+j*M))
  simpa only [mean,add_right_comm r,projectRow] using he

theorem project_mean (h : Function.Periodic u J) (hp : 0 < J) (L : ℕ) :
    mean J (projectRow J L u) = mean J u := by
  change mean J (fun r => mean J fun d => u (r+d*L)) = _
  rw [mean_comm J J (fun r d => u (r+d*L))]
  simp only [mean_shift h,mean_const hp]

theorem project_smaller (h : Function.Periodic u J) (hp : 0 < J) (hl : L ∣ J) :
    mean L (projectRow J L u) = mean J u :=
  (mean_reduce (project_periodic h L) hl hp).symm.trans (project_mean h hp _)

theorem project_contract (hu : Function.Periodic u J) (hv : Function.Periodic v J)
    (hp : 0 < J) (L : ℕ) :
    spread J (projectRow J L u) (projectRow J L v) ≤ spread J u v := by
  unfold spread
  rw [← project_mean (distance_periodic hu hv) hp L]
  apply mean_le
  intro r _
  change |mean J (fun d => u (r+d*L)) - mean J (fun d => v (r+d*L))| ≤ _
  rw [← mean_sub]
  exact mean_abs _ _

theorem spread_eq (J : ℕ) (u v : ℕ → ℝ) : spread J u v = distance J u v/J := rfl

theorem spread_reduce (hu : Function.Periodic u L) (hv : Function.Periodic v L)
    (hl : L ∣ J) (hj : 0 < J) : spread J u v = spread L u v :=
  mean_reduce (distance_periodic hu hv) hl hj

theorem project_move (J L d : ℕ) (u : ℕ → ℝ) :
    moveRow d (projectRow J L u) = projectRow J L (moveRow d u) := by
  funext r
  unfold projectRow moveRow
  simp only [add_right_comm r d]

theorem motion_contract (hu : Function.Periodic u J) (hj : 0 < J)
    (hl : L ∣ J) (d : ℕ) :
    spread L (projectRow J L u) (moveRow d (projectRow J L u)) ≤ spread J u (moveRow d u) := by
  have he := project_periodic hu L
  rw [← spread_reduce he (moved_periodic he _) hl hj,project_move]
  exact project_contract hu (moved_periodic hu d) hj L

theorem motion_single (hu : Function.Periodic u J) (hj : 0 < J)
    (hl : L ∣ J) (hm : M ∣ J) (d : ℕ) :
    spread L (projectRow J L u) (moveRow (d*M) (projectRow J L u)) ≤
      2 * spread J u (projectRow J M u) := by
  refine (motion_contract hu hj hl _).trans ?_
  have h := motion_compare hu (repeats (project_periodic hu M) hm) (d*M)
  rw [motion_zero (project_periodic hu M) (dvd_mul_left M d),add_zero] at h
  rw [spread_eq,spread_eq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end
end Arithmetic.ContinuousTime
