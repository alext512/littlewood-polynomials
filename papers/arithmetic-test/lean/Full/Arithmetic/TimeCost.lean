import Arithmetic.StepCost
import Arithmetic.TimeSlack
import Arithmetic.RestoreGrid

/-! Smoothing has quadratic total moment cost and recovers at least the
sum of the truncated column deficits. -/
namespace Arithmetic
open Finset
noncomputable section

def smooth (T B : ℕ) (f : Table) : Table := fun i j => blur T B (fun t => f t j) i
def column (T : ℕ) (f : Table) (j : ℕ) := ∑ i ∈ range T, f i j
def deficit (T B : ℕ) (f : Table) (j : ℕ) :=
  min ((B:ℝ)/32) (T - |column T f j|)
def smoothError (m T J B : ℕ) := (J:ℝ) * (5*(m:ℝ)^200*(B:ℝ)^2/T)

variable {m k T J B : ℕ} {a : ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {f : Table} {s t : Finset ℕ}

theorem blur_difference (T : ℕ) (hb : 0 < B) (u : ℕ → ℝ) (i : ℕ) :
    blur T B u i - u i =
      (∑ d ∈ range B, (timeStep T d u i - 2*u i)) / (2*(B:ℝ)) := by
  rw [blur,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div]
  congr 1
  field_simp
  ring

theorem SmoothTest.blur_cost (h : SmoothTest a g) (hb : 0 < B) (ht : B ≤ T) :
    ∑ i ∈ range T, |blur T B (atTime T g) i - atTime T g i| ≤ 5*a*(B:ℝ)^2/T := by
  let f := fun i d => timeStep T d (atTime T g) i - 2*atTime T g i
  let C := 5*a*(B:ℝ)^2/T
  have ha := h.pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hp : (0:ℝ) < B := by exact_mod_cast hb
  have he (i : ℕ) :
      |blur T B (atTime T g) i - atTime T g i| ≤
        (∑ d ∈ range B, |f i d|) / (2*B) := by
    rw [blur_difference _ hb,abs_div,abs_of_pos (by positivity : 0 < 2*(B:ℝ))]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
  refine (sum_le_sum (s := range T) (fun i _ => he i)).trans ?_
  rw [← Finset.sum_div,sum_comm,div_le_iff₀ (by positivity)]
  have hs (d : ℕ) (hd : d ∈ range B) : ∑ i ∈ range T, |f i d| ≤ C := by
    have hh := (mem_range.mp hd).le
    apply (h.step_cost (hb.trans_le ht) (hh.trans ht)).trans
    unfold C
    gcongr
  refine (sum_le_card_nsmul _ _ C hs).trans ?_
  rw [card_range,nsmul_eq_mul]
  change (B:ℝ)*C ≤ C*(2*B)
  linarith [mul_nonneg hp.le hC]

theorem SmoothTest.test_cost (h : SmoothTest a g) (hb : 0 < B) (ht : B ≤ T)
    (hu : ∀ i < T, |u i| ≤ 1) :
    ∑ i ∈ range T, u i * atTime T g i ≤
      (∑ i ∈ range T, blur T B u i * atTime T g i) + 5*a*(B:ℝ)^2/T := by
  have he := blur_adj u (atTime T g) ht
  simp_rw [mul_comm (atTime T g _) (blur _ _ _ _)] at he
  rw [← he,← sub_le_iff_le_add',← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (h.blur_cost hb ht)
  intro i hi
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i (mem_range.mp hi))

theorem TableBound.smooth (hf : TableBound T J f a) (hb : 0 < B) (ht : B ≤ T) :
    TableBound T J (Arithmetic.smooth T B f) a :=
  fun _ hi j hj => blur_bound (fun k hk => hf k hk j hj) hi hb ht

theorem smooth_preserves (hs : Roster m k s) (hst : t ⊆ s)
    (hf : TableBound T J f 1) (hb : 0 < B) (ht : B ≤ T) :
    Preserves m k T J s t f (smooth T B f) (smoothError m T J B) := by
  intro Q hQ
  have he (j : ℕ) (hj : j ∈ range J) :=
    (hQ.smooth hs hst j).test_cost hb ht (fun i hi => hf i hi j (mem_range.mp hj))
  have hh := sum_le_sum he
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  unfold value gridSum
  rw [sum_comm,sum_comm (s := range T)]
  exact hh

theorem smooth_slack (hf : TableBound T J f 1) (hb : 8 ≤ B) (ht : B ≤ T) :
    ∑ j ∈ range J, deficit T B f j ≤ slack T J (smooth T B f) := by
  rw [slack,gridSum,sum_comm]
  exact sum_le_sum fun j hj => blur_slack (fun i hi => hf i hi j (mem_range.mp hj)) hb ht

end
end Arithmetic
