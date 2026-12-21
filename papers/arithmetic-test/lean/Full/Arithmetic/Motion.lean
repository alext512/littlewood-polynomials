import Arithmetic.Conditional
import Arithmetic.TimeCost

/-! The L¹ distances of columns after a projection. Use the same
residue space for every divisor, with repetition of the shorter columns. -/
namespace Arithmetic
open Finset
noncomputable section

def distance (J : ℕ) (u v : ℕ → ℝ) := ∑ j ∈ range J, |u j-v j|
def moveRow (d : ℕ) (u : ℕ → ℝ) := fun j => u (j+d)
def motion (J d : ℕ) (u : ℕ → ℝ) := distance J u (moveRow d u)

variable {T J L M d : ℕ} {f : Table} {u v w : ℕ → ℝ}

theorem distance_nonneg (J : ℕ) (u v : ℕ → ℝ) : 0 ≤ distance J u v :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem distance_symm (J : ℕ) (u v : ℕ → ℝ) : distance J u v = distance J v u :=
  sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem distance_triangle (J : ℕ) (u v w : ℕ → ℝ) :
    distance J u w ≤ distance J u v + distance J v w := by
  rw [distance,distance,distance,← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem moved_periodic (h : Function.Periodic u J) (d : ℕ) :
    Function.Periodic (moveRow d u) J :=
  fun i => by rw [moveRow,moveRow,add_right_comm,h _]

theorem distance_periodic (hu : Function.Periodic u J) (hv : Function.Periodic v J) :
    Function.Periodic (fun j => |u j - v j|) J :=
  fun j => by dsimp only; rw [hu _,hv _]

theorem distance_move (hu : Function.Periodic u J) (hv : Function.Periodic v J) (d : ℕ) :
    distance J (moveRow d u) (moveRow d v) = distance J u v :=
  period_sum (distance_periodic hu hv) d

theorem motion_compare (hu : Function.Periodic u J) (hv : Function.Periodic v J) (d : ℕ) :
    motion J d u ≤ 2*distance J u v + motion J d v := by
  have hh := distance_triangle J u v (moveRow d u)
  have he := distance_triangle J v (moveRow d v) (moveRow d u)
  rw [distance_move hv hu,distance_symm J v u] at he
  unfold motion
  linarith only [hh,he]

theorem motion_zero (hv : Function.Periodic v L) (hd : L ∣ d) (J : ℕ) : motion J d v = 0 := by
  simp only [motion,distance,moveRow,show ∀ j, v (j+d) = v j from repeats hv hd,
    sub_self,abs_zero,sum_const_zero]

theorem motion_cap (hu : Function.Periodic u L) (hl : L ∣ J) (hj : 0 < J) (d j : ℕ) :
    (J:ℝ) * |u j - u (j+d)| ≤ L * motion J d u :=
  period_cap (distance_periodic hu (moved_periodic hu d)) hl hj (fun _ => abs_nonneg _) j

theorem column_periodic (h : ∀ i, Function.Periodic (f i) L) (T : ℕ) :
    Function.Periodic (column T f) L :=
  fun j => sum_congr rfl fun i _ => h i j

theorem TableBound.column (h : TableBound T J f 1) (j : ℕ) (hj : j < J) :
    |Arithmetic.column T f j| ≤ T := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [card_range,nsmul_eq_mul,mul_one] using sum_le_card_nsmul (range T)
    (fun i => |f i j|) 1 fun i hi => h i (mem_range.mp hi) j hj

theorem projected_periodic (h : ∀ i, Function.Periodic (f i) J) (L T : ℕ) :
    Function.Periodic (column T (projectTable J L f)) L :=
  column_periodic (fun i => project_periodic (h i) L) T

theorem projection_error (h : ∀ i, Function.Periodic (f i) J)
    (hf : TableBound T J f 1) (hj : 0 < J) (hl : L ∣ J) :
    distance J (column T f) (column T (projectTable J L f)) ≤ 2 * slack T J (projectTable J L f) := by
  unfold distance column
  simp only [← sum_sub_distrib]
  refine (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm,slack,gridSum,mul_sum]
  exact sum_le_sum fun i hi => project_distance (h i) hj (hf i (mem_range.mp hi)) hl

end
end Arithmetic
