import Arithmetic.PeriodSum
import Arithmetic.RestoreGrid

/-! Conditional averaging modulo a divisor of the short period.
The two tests of §22 will use different divisors of the same grid. -/
namespace Arithmetic
open Finset
noncomputable section

def projectRow (J L : ℕ) (u : ℕ → ℝ) (j : ℕ) := (∑ d ∈ range J, u (j+d*L))/J
def projectTable (J L : ℕ) (f : Table) : Table := fun i => projectRow J L (f i)
def polarity (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

variable {m k T J L : ℕ} {u v : ℕ → ℝ} {a : ℝ} {f : Table} {s t : Finset ℕ}

theorem project_periodic (h : Function.Periodic u J) (L : ℕ) :
    Function.Periodic (projectRow J L u) L := by
  intro j
  have hh : Function.Periodic (fun d => u (j+d*L)) J := by
    intro d
    dsimp only
    rw [add_mul,← add_assoc]
    exact repeats h (dvd_mul_right J L) _
  have he := period_sum hh 1
  simp only [add_mul,one_mul] at he
  rw [projectRow,projectRow,← he]
  exact congrArg (· / (J:ℝ)) (sum_congr rfl fun d _ =>
    congrArg u (show j+L+d*L = j+(d*L+L) by omega))

theorem project_bound (h : Function.Periodic u J) (hj : 0 < J)
    (hu : ∀ i < J, |u i| ≤ a) (L j : ℕ) : |projectRow J L u j| ≤ a := by
  rw [projectRow,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J),
    div_le_iff₀ (by exact_mod_cast hj)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ a ?_).trans ?_)
  · intro d _
    rw [← period_mod h]
    exact hu _ (Nat.mod_lt _ hj)
  · rw [card_range,nsmul_eq_mul,mul_comm]

theorem project_same (h : Function.Periodic u J) (hv : Function.Periodic v L)
    (hj : 0 < J) (hl : L ∣ J) :
    ∑ j ∈ range J, projectRow J L u j*v j = ∑ j ∈ range J, u j*v j := by
  simp only [projectRow,div_mul_eq_mul_div,← Finset.sum_div,sum_mul]
  rw [sum_comm]
  simp only [period_sum_iff h hv hl,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hj.ne' : (J:ℝ) ≠ 0)]

theorem polarity_mul (x : ℝ) : x * polarity x = |x| := by
  unfold polarity
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (not_le.mp h),mul_neg_one]

theorem sign_distance {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x-y| ≤ (1-x*polarity y)+(1-y*polarity y) := by
  unfold polarity
  rw [abs_le] at hx hy ⊢
  split_ifs <;> constructor <;> linarith

theorem project_distance (h : Function.Periodic u J) (hj : 0 < J)
    (hu : ∀ i < J, |u i| ≤ 1) (hl : L ∣ J) :
    ∑ j ∈ range J, |u j - projectRow J L u j| ≤
      2 * ∑ j ∈ range J, (1-|projectRow J L u j|) := by
  let v := projectRow J L u
  have hh : Function.Periodic (fun j => polarity (v j)) L := (project_periodic h L).comp polarity
  have he := project_same h hh hj hl
  change ∑ j ∈ range J, v j * polarity (v j) = ∑ j ∈ range J, u j * polarity (v j) at he
  refine (sum_le_sum (s := range J) fun j hj' => sign_distance (hu j (mem_range.mp hj'))
    (project_bound h hj hu L j)).trans ?_
  change ∑ j ∈ range J, ((1-u j*polarity (v j))+(1-v j*polarity (v j))) ≤
    2 * ∑ j ∈ range J, (1-|v j|)
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← he]
  simp only [polarity_mul,two_mul,le_refl]

theorem TableBound.project (h : TableBound T J f a)
    (hf : ∀ i, Function.Periodic (f i) J) (hj : 0 < J) (L : ℕ) :
    TableBound T J (projectTable J L f) a :=
  fun i hi j _ => project_bound (hf i) hj (h i hi) L j

theorem Cut.project_preserves (hc : Cut s t L) (hf : ∀ i, Function.Periodic (f i) J)
    (hj : 0 < J) (hl : L ∣ J) (m k T : ℕ) :
    Preserves m k T J s t f (projectTable J L f) 0 := by
  intro Q _
  rw [add_zero]
  apply le_of_eq
  unfold value gridSum
  exact sum_congr rfl fun i _ =>
    (project_same (hf i) ((hc.signal_period Q (Margin.node T i)).comp Complex.re) hj hl).symm

end
end Arithmetic
