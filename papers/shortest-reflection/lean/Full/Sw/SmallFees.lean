import Sw.SmallSix

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}
def adjacent (v : Tag) := 42410 ≤ v.1 ∧ v.1 < 42473 ∧ v.2 = 0

instance (v : Tag) : Decidable (adjacent v) := by unfold adjacent; infer_instance

def tariff (v : Tag) :=
  (if v=frame3.endTag then sharedRate else 0)+
  (if v=tag 3 5 then 65000000000000 else 0)+
  (if v=tag 42433 0 then 1500000000000 else 0)+
  (if v=tag 42437 0 then 1500000000000 else 0)+
  (if v.1=frame3.P then 10000000000 else 0)+
  (if adjacent v then 10000000000 else 0)+65536

theorem near_card (I : Finset Tag) : (I.filter adjacent).card ≤ 63 := by
  let f (v : Tag) := v.1-42410
  have g : Set.InjOn f (I.filter adjacent) := by
    intro x hx y hy e
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    unfold adjacent at *
    unfold f at e
    exact Prod.ext (by omega) (by omega)
  rw [←card_image_of_injOn g,←card_range 63]
  refine card_le_card ?_
  intro j hj
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  have b := (mem_filter.mp hv).2
  rw [mem_range]
  unfold adjacent at b
  unfold f
  omega

theorem total_at (I : Finset Tag) (a : I.card ≤ 2^18)
    (b : (I.filter fun v => v.1=frame3.P).card ≤ 8) :
    (∑ v ∈ I, tariff v) ≤ maxFee := by
  unfold tariff
  simp only [sum_add_distrib]
  rw [←sum_filter (p:=fun v : Tag => v.1=frame3.P),←sum_filter (p:=adjacent),
      sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have z : (I.filter fun v => adjacent v).card ≤ 63 := near_card I
  have c := single_charge I frame3.endTag sharedRate
  have d := single_charge I (tag 3 5) 65000000000000
  have e := single_charge I (tag 42433 0) 1500000000000
  have f := single_charge I (tag 42437 0) 1500000000000
  unfold sharedRate maxFee at *
  omega

theorem total : (∑ v ∈ frame3.flex, tariff v) ≤ maxFee :=
  total_at _ ((card_le_card (filter_subset _ _)).trans frame3.card) (special_card frame3)

theorem tariff_sites (i : ℕ) :
    jet_fee i+primary_fee i ≤ tariff jetTag + tariff frame3.endTag :=
  le_trans (merge_fee i) (by decide +kernel)

theorem tariff_three (i : ℕ) : base3price i ≤ tariff (tag 3 i) := by
  rw [tariff,if_pos (show (tag 3 i).1=frame3.P from rfl),base3price]
  split
  next e =>
    rw [e,if_pos rfl]; omega
  next => omega

theorem regular_fee (v : Tag) : 65536 ≤ tariff v := Nat.le_add_left _ _

theorem close_fee (h : adjacent v) : 10000000000 ≤ tariff v := by
  rw [tariff,if_pos h]; omega

theorem two_fee (h : v=tag 42433 0 ∨ v=tag 42437 0) :
    1500000000000 ≤ tariff v := by rcases h with rfl|rfl <;> decide

end Little

end
end Shortest.Frequency
