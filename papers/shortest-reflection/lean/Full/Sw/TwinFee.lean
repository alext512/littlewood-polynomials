import Sw.Fees

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {p i j d k n r a b c m : ℕ} {s : Frame}

def twin (v : Tag) :=
  if v=frame31.endTag then principalFee else
  if v.1=31 then reserved else 2*fee31 v

theorem twin_end : twin frame31.endTag=principalFee := if_pos rfl

theorem twin_inner (e : v.1=31) : reserved ≤ twin v := by
  rw [twin,if_pos e]
  split <;> decide

theorem twin_outer (e : v.1≠31) : twin v=2*fee31 v := by
  have g : v ≠ frame31.endTag := fun a => e (congrArg Prod.fst a)
  rw [twin,if_neg g,if_neg e]

theorem twin_point (v : Tag) :
    twin v ≤ (if v=frame31.endTag then principalFee-reserved else 0)+
      (if v=tag 3953393 0 then 2*reserved else 0)+
      (if v.1=frame31.P then reserved else 0)+2 := by
  rw [show frame31.P=31 from rfl]
  by_cases b : v=frame31.endTag
  · subst v
    rw [twin_end,if_pos rfl,if_pos (show frame31.endTag.1 = 31 from rfl)]
    unfold principalFee reserved
    omega
  rw [twin,if_neg b,if_neg b]
  by_cases c : v.1=31
  · rw [if_pos c,if_pos c]
    omega
  rw [if_neg c,if_neg c,fee31,if_neg b]
  by_cases t : v=tag 3953393 0
  · rw [if_pos t,if_pos (Or.inr t)]
    omega
  rw [if_neg t,if_neg (not_or.mpr ⟨c,t⟩)]

theorem twin_total_at (I : Finset Tag) (a : I.card ≤ 2^25) (b : (I.filter fun v => v.1=frame31.P).card ≤ 4) : (∑ v ∈ I, twin v) ≤ maxFee := by
  apply (sum_le_sum (s:=I) (fun v _ => twin_point v)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter (p:=fun v : Tag => v.1=frame31.P),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have t := single_charge I frame31.endTag (principalFee-reserved)
  have u := single_charge I (tag 3953393 0) (2*reserved)
  unfold maxFee reserved principalFee at *
  omega

theorem twin_total : (∑ v ∈ frame31.flex, twin v) ≤ maxFee :=
  twin_total_at _ ((card_le_card (filter_subset _ _)).trans frame31.card) (special_card frame31)

end
end Shortest.Frequency
