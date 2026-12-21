import Arithmetic.FourIntervals
import Arithmetic.MeanDeficit

/-! The example in §24 with exactly the period-two smoothing operator of §21. -/
namespace Arithmetic.Jumps
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section

variable {d t : ℝ}

theorem bounded : ContinuousTime.OnUnit signal 1 := by
  refine ⟨?_,fun t _ => (absolute t).le⟩
  have he (a : ℝ) : Measurable (step a) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  exact ((measurable_const.sub (measurable_const.mul (he _))).add
    (measurable_const.mul (he _))).sub (measurable_const.mul (he _))

theorem ends (hu : d < 1/8) (hl : -d ≤ t) (ht : t ≤ 1+d) :
    ContinuousTime.extend signal t = signal t := by
  have hm (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      ContinuousTime.extend signal x = signal x := by rw [ContinuousTime.extend,ContinuousTime.fold_self hx]
  rcases lt_or_ge t 0 with h|h
  · have hh := (even_ends hu (show 0 ≤ -t by linarith) (by linarith)).1
    rw [neg_neg] at hh
    exact (ContinuousTime.extend_even signal t).symm.trans
      ((hm _ ⟨by linarith,by linarith⟩).trans hh.symm)
  rcases le_or_gt t 1 with h'|h'
  · exact hm _ ⟨h,h'⟩
  have hh := (even_ends hu (show 0 ≤ t-1 by linarith) (by linarith)).2
  rw [show 1+(t-1) = t by ring,show 1-(t-1) = 2-t by ring] at hh
  calc
    _ = ContinuousTime.extend signal (-t) := (ContinuousTime.extend_even signal t).symm
    _ = ContinuousTime.extend signal (2-t) := by
      rw [show 2-t = -t+2 by ring,ContinuousTime.extend_periodic signal (-t)]
    _ = signal (2-t) := hm _ ⟨by linarith,by linarith⟩
    _ = signal t := hh.symm

theorem smooth_agrees (hd : 0 < d) (hu : d < 1/8) (ht : t ∈ Icc (0:ℝ) 1) :
    ContinuousTime.smooth d signal t = average d signal t := by
  unfold ContinuousTime.smooth average
  congr 1
  apply agree (by linarith)
  intro x hx hx'
  exact ends hu (by linarith [ht.1]) (by linarith [ht.2])

theorem exact_example (hd : 0 < d) (hu : d < 1/8) :
    let f := ContinuousTime.smooth d signal
    (∫ t in (0:ℝ)..1, signal t) = 0 ∧ ContinuousTime.deficit signal = 0 ∧
    (∫ t in (0:ℝ)..1, f t) = 0 ∧ ContinuousTime.deficit f = 3*d ∧
    (∀ t ∈ Icc (0:ℝ) 1, 1 - |f t| = tent d (1/4) t + tent d (1/2) t + tent d (3/4) t) ∧
    (∀ x ∈ ({1/4,1/2,3/4} : Set ℝ), (∫ t in (0:ℝ)..1, tent d x t) = d) ∧
    (∫ t in (0:ℝ)..1, t*f t) - (∫ t in (0:ℝ)..1, t*signal t) = d^2/3 := by
  refine ⟨initial.1,initial.2,(ContinuousTime.preserve bounded hd).trans initial.1,
    ?_,?_,?_,?_⟩
  · refine Eq.trans ?_ (area hd hu)
    apply agree zero_le_one
    intro t ht ht'
    rw [smooth_agrees hd hu ⟨ht.le,ht'⟩]
  · intro t ht
    rw [smooth_agrees hd hu ht,deficit hd hu]
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> exact tent_integral hd (by linarith) (by linarith)
  · refine Eq.trans ?_ (moment hd hu)
    congr 1
    apply agree zero_le_one
    intro t ht ht'
    rw [smooth_agrees hd hu ⟨ht.le,ht'⟩]

end
end Arithmetic.Jumps
