import Sw.BillExterior

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

open Little
variable {A : ℤ[X]} {I : Finset Tag}
theorem exterior_small (l : I.card ≤ 2^18) (h : ∀ v ∈ I, v.1 ≠ frame3.P) :
    ∑ v ∈ I, tariff v ≤ 4000000000000 := by
  have t : ∀ v ∈ I, tariff v =
      (if v=tag 42433 0 then 1500000000000 else 0)+
      (if v=tag 42437 0 then 1500000000000 else 0)+
      (if adjacent v then 10000000000 else 0)+65536 := by
    intro v hv
    have e := h v hv
    have u : v ≠ frame3.endTag := fun z => e (congrArg Prod.fst z)
    have w : v ≠ tag 3 5 := fun z => e (congrArg Prod.fst z)
    rw [tariff,if_neg u,if_neg w,if_neg e,zero_add,zero_add,add_zero]
  rw [sum_congr rfl t]
  simp only [sum_add_distrib]
  rw [←sum_filter (p:=adjacent),sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have z : (I.filter fun v => adjacent v).card ≤ 63 := near_card I
  have a := single_charge I (tag 42433 0) 1500000000000
  have b := single_charge I (tag 42437 0) 1500000000000
  omega

theorem excluded_slot (hv : v ∈ exterior s) : v ∈ s.fresh.erase (tag s.P 6) := by
  have h := exterior_data hv
  exact mem_erase.mpr ⟨fun z => h.2.1 (congrArg Prod.fst z),h.1⟩

theorem ex_ne (s : Frame) : ∀ v ∈ exterior s, v.1 ≠ s.P :=
  fun _ h => (exterior_data h).2.1

theorem ex_done (s : Frame)
    (a : ∀ v ∈ s.fresh.erase (tag s.P 6), ∃ Y, Wide s v r A Y) :
    ∀ v ∈ exterior s, ∃ Y, Wide s v r A Y :=
  fun v h => a v (excluded_slot h)

theorem ex_input (s : Frame)
    (h : ∀ v : Tag, Nat.Prime v.1 → idx v ≤ s.U → v.1 ≠ 2 → s.cut v.2 < v.1 → v.1 ≠ s.P →
      2*denom*idx v*4*v.1^s.bill H v ≤ small*tariff v) :
    ∀ v ∈ exterior s, 2*denom*idx v*4*v.1^s.bill H v ≤ small*tariff v := by
  intro v hv
  obtain ⟨_,e,p,d,u,o⟩ := exterior_data hv
  exact h v p d u o e

theorem paper_42 (a : Rounded small A) (f : Tag → ℕ)
    (fe : ∀ v ∈ exterior frame3, f v < idx v) :
    ∑ v ∈ exterior frame3, peak_cost A v 0 small (f v) < 9/1000 := by
  have t := exterior_small (I:=exterior frame3) (exterior_card frame3) (ex_ne frame3)
  apply lt_of_le_of_lt (exterior_sum (r:=H) frame3 a.left.len
    (by decide : 0 < 2*denom) (ex_input frame3 (fun _ => outer_charge3))
    (ex_done frame3 (A:=A) (r:=H) a.done) f fe t) (by norm_num [denom])

end Price

end
end Shortest.Frequency
