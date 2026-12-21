import Sw.Frame

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k : ℕ} {s : Frame}

theorem factor_monic (v : Tag) : (factor v).Monic := cyclotomic.monic _ _
theorem factor_len (v : Tag) : (factor v).natDegree = (idx v).totient :=
  natDegree_cyclotomic _ _

theorem Frame.complete_monic (s : Frame) (r : ℕ) : (s.complete r).Monic :=
  (monic_X_sub_C (1:ℤ)).pow r |>.mul (monic_prod_of_monic _ _ fun v _ => (factor_monic v).pow _)

theorem Frame.beginning_monic (s : Frame) (r : ℕ) : (s.beginning r).Monic :=
  (monic_X_sub_C (1:ℤ)).pow r |>.mul (monic_prod_of_monic _ _ fun v _ => (factor_monic v).pow _)

theorem Frame.cycle_degree (s : Frame) : s.cycle.natDegree ≤ 2*s.U^2 := by
  refine le_trans (natDegree_prod_le s.tests (fun v => factor v ^ s.count v)) ?_
  calc
    _ ≤ ∑ _ ∈ s.tests, 2*s.U := by
      refine sum_le_sum fun v hv => ?_
      rw [natDegree_pow,factor_len,mul_comm]
      exact Frame.margin hv
    _ = s.tests.card*(2*s.U) := by rw [sum_const,smul_eq_mul]
    _ ≤ 2*s.U^2 := le_trans (Nat.mul_le_mul_right _ s.card) (le_of_eq (by ring))

theorem Frame.degree (s : Frame) (r : ℕ) : (s.complete r).natDegree ≤ r+2*s.U^2 := by
  apply le_trans natDegree_mul_le
  rw [natDegree_pow,show ((X:ℤ[X])-1).natDegree=1 by simpa using natDegree_X_sub_C (1:ℤ),mul_one]
  exact Nat.add_le_add_left s.cycle_degree _

theorem Frame.full_id (s : Frame) (r : ℕ) :
    s.beginning r * (∏ v ∈ s.flex, factor v) = s.complete r := by
  unfold Frame.beginning Frame.complete Frame.cycle Frame.mult Frame.flex
  rw [mul_assoc,prod_filter,←prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  by_cases f : s.Free v
  · rw [if_pos f,← pow_succ,Frame.full_step (mem_filter.mpr ⟨hv,f⟩)]
  · rw [if_neg f,mul_one,Frame.start,if_neg f]

theorem Frame.begin_dvd (s : Frame) (r : ℕ) : s.beginning r ∣ s.complete r :=
  ⟨_,(s.full_id r).symm⟩

def Frame.change (s : Frame) (r : ℕ) (v : Tag) :=
  s.beginning r * (∏ w ∈ s.flex.erase v, factor w)

theorem Frame.change_id (hv : v ∈ s.flex) (r : ℕ) :
    factor v * s.change r v = s.complete r := by
  rw [Frame.change,mul_left_comm,mul_prod_erase _ _ hv,s.full_id r]

theorem Frame.change_dvd (hv : v ∈ s.flex) (r : ℕ) :
    s.change r v ∣ s.complete r := by
  rw [← Frame.change_id hv]
  exact dvd_mul_left _ _

theorem Frame.primary (hv : v ∈ s.tests) (r : ℕ) :
    factor v ^ s.start v ∣ s.beginning r :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun v => factor v ^ s.start v) hv) _

theorem Frame.interfere (hw : w ∈ s.flex) (ne : w ≠ v) (r : ℕ) :
    factor w ^ s.count w ∣ s.change r v := by
  rw [← Frame.full_step hw,pow_succ]
  exact mul_dvd_mul (Frame.primary (mem_filter.mp hw).1 r)
    (dvd_prod_of_mem factor (mem_erase.mpr ⟨ne,hw⟩))

end
end Shortest.Frequency
