import Sw.BillPrimary

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

open Little
variable {A : ℤ[X]} {I : Finset Tag}
def exterior (s : Frame) : Finset Tag := s.flex.filter fun v => v.1 ≠ s.P

theorem exterior_card (s : Frame) : (exterior s).card ≤ s.U :=
  (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans s.card

theorem exterior_data (h : v ∈ exterior s) :
    v ∈ s.fresh ∧ v.1 ≠ s.P ∧ Nat.Prime v.1 ∧ idx v ≤ s.U ∧ v.1 ≠ 2 ∧ s.cut v.2 < v.1 := by
  obtain ⟨g,e⟩ := mem_filter.mp h
  have t := Frame.flex_member s v g
  exact ⟨mem_erase.mpr ⟨fun f => e (congrArg Prod.fst f),g⟩,e,t.1,t.2.1,
    (show s.Free v from (mem_filter.mp g).2).resolve_left e⟩

theorem exterior_cost (h : v ∈ exterior s) (l : A.natDegree < n)
    (wide : ∃ F, Wide s v r A F) (hi : i < idx v) (pc : 0 < c)
    (cost : c*idx v*4*v.1^s.bill r v ≤ n*k) :
    peak_cost A v 0 n i ≤ (k:ℝ)/c := by
  obtain ⟨m,e,_⟩ := exterior_data h
  have f := (mem_erase.mp m).2
  obtain ⟨F,u⟩ := wide
  have g := paper_34_63 f u l hi
  rw [Adjustments.height,Frame.external_start f e,mul_zero,add_zero,Nat.factorial_zero,Nat.cast_one,mul_one] at g
  rw [peak_cost,pow_zero,mul_one,zero_add,pow_one]
  apply (mul_le_mul_of_nonneg_left g (by positivity)).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by exact_mod_cast Nat.zero_lt_of_lt l : (0:ℝ)<n)
    (by exact_mod_cast pc : (0:ℝ)<c)]
  have t : (c:ℝ)*idx v*4*v.1^s.bill r v ≤ (n:ℝ)*k := by exact_mod_cast cost
  convert t using 1 <;> ring

theorem exterior_sum {K : Tag → ℕ} (s : Frame) (l : A.natDegree < n) (pc : 0 < c)
    (cost : ∀ v ∈ exterior s, c*idx v*4*v.1^s.bill r v ≤ n*K v)
    (wide : ∀ v ∈ exterior s, ∃ F, Wide s v r A F)
    (f : Tag → ℕ) (fe : ∀ v ∈ exterior s, f v < idx v)
    (total : (∑ v ∈ exterior s, K v) ≤ M) :
    ∑ v ∈ exterior s, peak_cost A v 0 n (f v) ≤ (M:ℝ)/c := by
  apply (sum_le_sum (g:=fun v => (K v:ℝ)/c)
    (fun v hv => exterior_cost hv l (wide v hv) (fe v hv) pc (cost v hv))).trans
  rw [←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast total) (Nat.cast_nonneg _)

end Price

end
end Shortest.Frequency
