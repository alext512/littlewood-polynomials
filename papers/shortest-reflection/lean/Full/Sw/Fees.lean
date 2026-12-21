import Sw.Tally

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k n r a b c m : ℕ} {s : Frame}

def denom : ℕ := 10^15
def maxFee : ℕ := 999300000000000
def principalFee : ℕ := 998700000000000
def reserved : ℕ := 10^11

def fee31 (v : Tag) :=
  if v=frame31.endTag then principalFee else
  if v.1=31 ∨ v=tag 3953393 0 then reserved else 1

theorem single_charge (I : Finset Tag) (a : Tag) (k : ℕ) :
    (∑ v ∈ I, if v=a then k else 0) ≤ k := by
  rw [sum_ite_eq']
  split <;> simp

theorem special_card (s : Frame) :
    (s.flex.filter (fun v => v.1=s.P)).card ≤ s.m+1 := by
  let I := s.flex.filter (fun v => v.1=s.P)
  have g : Set.InjOn (Prod.snd : Tag → ℕ) I := fun _ h _ a e =>
    Prod.ext ((mem_filter.mp h).2.trans (mem_filter.mp a).2.symm) e
  rw [←card_image_of_injOn g,←card_range (s.m+1)]
  refine card_le_card ?_
  intro i hi
  obtain ⟨v,h,rfl⟩ := mem_image.mp hi
  obtain ⟨m,e⟩ := mem_filter.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le ((Frame.member.mp (mem_filter.mp m).1).2.2 e))

theorem total_at (I : Finset Tag) (a : I.card ≤ 2^25) (b : (I.filter fun v => v.1=frame31.P).card ≤ 4) : (∑ v ∈ I, fee31 v) ≤ maxFee := by
  have g (v : Tag) : fee31 v ≤
      (if v=frame31.endTag then principalFee else 0)+
      (if v=tag 3953393 0 then reserved else 0)+
      (if v.1=frame31.P then reserved else 0)+1 := by
    rw [fee31,show frame31.P=31 from rfl]
    by_cases b1 : v.1=31
    · simp [b1];split_ifs <;> omega
    by_cases b2 : v=tag 3953393 0
    · simp only [b1,b2];split_ifs <;> omega
    simp only [b1,b2,or_self,if_false]
    split <;> omega
  apply (sum_le_sum (s:=I) (fun v _ => g v)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter (p:=fun v : Tag => v.1=frame31.P),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have t := single_charge I frame31.endTag principalFee
  have u := single_charge I (tag 3953393 0) reserved
  unfold maxFee reserved principalFee at *
  omega

theorem fee_total : (∑ v ∈ frame31.flex, fee31 v) ≤ maxFee :=
  total_at _ ((card_le_card (filter_subset _ _)).trans frame31.card) (special_card frame31)

theorem fee_end : fee31 frame31.endTag = principalFee := if_pos rfl

theorem fee_regular (v : Tag) : 1 ≤ fee31 v := by
  rw [fee31]; split_ifs <;> decide

theorem fee_special (h : v.1=31 ∨ v=tag 3953393 0) : reserved ≤ fee31 v := by
  rw [fee31,if_pos h]
  split <;> decide

end
end Shortest.Frequency
