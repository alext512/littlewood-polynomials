import Sw.LeanPrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

def price (v : Tag) :=
  if v=frame31.endTag then basePrice else
  if v.1=31 then inside else 2*fee31 v

theorem price_end : price frame31.endTag=basePrice := if_pos rfl

theorem price_inner (e : v.1=31) : inside ≤ price v := by
  rw [price,if_pos e]
  split <;> decide

theorem price_outer (e : v.1≠31) : price v=2*fee31 v := by
  have g : v ≠ frame31.endTag := fun a => e (congrArg Prod.fst a)
  rw [price,if_neg g,if_neg e]

theorem price_point (v : Tag) :
    price v ≤ (if v=frame31.endTag then basePrice-inside else 0)+
      (if v=tag 3953393 0 then 2*reserved else 0)+
      (if v.1=frame31.P then inside else 0)+2 := by
  rw [show frame31.P=31 from rfl]
  by_cases b : v=frame31.endTag
  · subst v
    rw [price_end,if_pos rfl,if_pos (show frame31.endTag.1 = 31 from rfl)]
    unfold basePrice inside
    omega
  rw [price,if_neg b,if_neg b]
  by_cases c : v.1=31
  · rw [if_pos c,if_pos c]
    omega
  rw [if_neg c,if_neg c,fee31,if_neg b]
  by_cases t : v=tag 3953393 0
  · rw [if_pos t,if_pos (Or.inr t)]
    omega
  rw [if_neg t,if_neg (not_or.mpr ⟨c,t⟩)]

theorem price_total_at (I : Finset Tag) (a : I.card ≤ 2^25) (b : (I.filter fun v => v.1=frame31.P).card ≤ 4) : (∑ v ∈ I, price v) ≤ ceiling := by
  apply (sum_le_sum (s:=I) (fun v _ => price_point v)).trans
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_filter (p:=fun v : Tag => v.1=frame31.P),
    sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have t := single_charge I frame31.endTag (basePrice-inside)
  have u := single_charge I (tag 3953393 0) (2*reserved)
  unfold ceiling inside reserved basePrice at *
  omega

theorem price_total : (∑ v ∈ frame31.flex, price v) ≤ ceiling :=
  price_total_at _ ((card_le_card (filter_subset _ _)).trans frame31.card) (special_card frame31)

end Refinement

end
end Shortest.Frequency
