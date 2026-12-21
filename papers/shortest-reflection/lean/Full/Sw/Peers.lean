import Sw.Assemble

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r n : ℕ} {s : Frame}

def Frame.rest (s : Frame) (r : ℕ) (v : Tag) :=
  (X-1)^r * ∏ w ∈ s.tests.erase v, factor w^s.count w

def Frame.other (s : Frame) (v : Tag) :=
  (s.tests.erase v).filter fun w => w.1 = v.1

theorem Frame.strip (h : v ∈ s.flex) (r : ℕ) :
    s.change r v = factor v ^ s.start v * s.rest r v := by
  apply mul_left_cancel₀ (factor_monic v).ne_zero
  rw [Frame.change_id h,←mul_assoc,←pow_succ',Frame.full_step h,
    Frame.rest,mul_left_comm,mul_prod_erase _ (fun w => factor w ^ s.count w) (mem_filter.mp h).1]
  rfl

theorem Frame.other_inj (s : Frame) (v : Tag) :
    Set.InjOn (Prod.snd : Tag → ℕ) (s.other v) := by
  intro w h x k e
  exact Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) e

theorem Frame.other_lt (h : w ∈ s.other v) : w.2 < s.x ∧ w.2 ≠ v.2 := by
  obtain ⟨a,e⟩ := mem_filter.mp h
  obtain ⟨ne,t⟩ := mem_erase.mp a
  exact ⟨mem_range.mp (mem_product.mp (mem_filter.mp t).1).2,
         fun eq => ne (Prod.ext e eq)⟩

theorem Frame.other_sum (s : Frame) (v : Tag) : (s.other v).card ≤ s.x := by
  rw [← card_image_of_injOn (s.other_inj v),←card_range s.x]
  refine card_le_card ?_
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (Frame.other_lt hw).1

theorem Frame.rest_cost {g : Tag → ℕ} (a : v ∈ s.tests) (r : ℕ)
    (test : ∀ w ∈ s.other v, LocalDiv (idx v) (factor w ^ s.count w) (C (v.1:ℤ)^g w)) :
    LocalDiv (idx v) (s.rest r v)
      (C (v.1:ℤ)^(up r (idx v).totient + ∑ w ∈ s.other v, g w)) := by
  have hp := (Frame.member.mp a).1
  unfold Frame.rest
  rw [pow_add]
  apply (regular_cost hp (rfl : idx v=v.1^(v.2+1)) r).mul
  rw [Frame.other,sum_filter]
  apply LocalDiv.prod
  intro w hw
  split
  next e => exact test w (mem_filter.mpr ⟨hw,e⟩)
  next ne =>
    rw [pow_zero]
    have h := (distinct_pay hp (Frame.member.mp (mem_erase.mp hw).2).1 (Ne.symm ne)).pow (s.count w)
    rwa [one_pow] at h

def Tuned (s : Frame) (v : Tag) (r h : ℕ) : Prop :=
  LocalDiv (idx v) (s.rest r v) (C (v.1:ℤ)^h*(X^(v.1^v.2)-1)^s.start v)

end
end Shortest.Frequency
