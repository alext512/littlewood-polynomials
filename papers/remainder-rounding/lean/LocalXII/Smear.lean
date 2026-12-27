import LocalXII.Strides
import SignReserve.Box

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

def unitCost (d m : ℕ) := 2*(d:ℝ)^2/m

variable {L G : ℤ[X]} {d a m j : ℕ}

theorem smear (h : Signed L d) (g : GcdOf L d G) (room : 10*d^2 ≤ m)
    (side : (a ≤ j+G.natDegree ∧ j < a+G.natDegree) ∨
      (a+m ≤ j+G.natDegree ∧ j < a+m+G.natDegree)) :
    Box (column G) (Ico a (a+m)) (unitCost d m) (realCol (column G) j) := by
  classical
  have pm : 0 < m := lt_of_lt_of_le (by have := h.pos; positivity) room
  let U := steps d G.natDegree m
  have cnt : m ≤ 2*d*U.card := steps_big h.pos (g.rank h).2 room
  obtain ⟨b,hb⟩ := stride_room (L:=L) h.pos (g.rank h).1 side
  let P := sites L d b j
  let R := realCol (column G)
  have ex (t : ℕ) (ht : t ∈ U) :
      ∃ f : ℕ → ℝ, (∀ x, |f x| ≤ if x ∈ P t then 1 else 0) ∧
        ∑ x ∈ Ico a (a+m), f x • R x = R j := by
    obtain ⟨le,ok⟩ := hb t ht
    obtain ⟨c,bit,eq⟩ := copy_signs h g le j
    have sub : P t ⊆ Ico a (a+m) := fun i hi => mem_Ico.mpr (ok i hi)
    refine ⟨fun x => if x ∈ P t then (c x : ℝ) else 0,fun x => ?_,?_⟩
    · by_cases hx : x ∈ P t
      · simp only [if_pos hx]
        exact_mod_cast (bit x hx).abs.le
      · simp [hx]
    · have eq' := congrArg toR eq
      simp only [toR_sum,toR_smul] at eq'
      refine (sum_subset sub ?_).symm.trans ?_
      · intro x _ no
        simp [no]
      · refine (sum_congr rfl ?_).trans eq'
        intro x hx
        simp only [if_pos hx]
        rfl
  choose! f hf e using ex
  have pos : 0 < (U.card:ℝ) := by
    exact_mod_cast (show 0 < U.card by by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at cnt; omega)
  have posn : 0 < (m:ℝ) := by exact_mod_cast pm
  refine ⟨fun x => (U.card:ℝ)⁻¹ * ∑ t ∈ U, f t x,fun x _ => ?_,?_⟩
  · have total : |∑ t ∈ U, f t x| ≤ (d:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply (sum_le_sum (fun t ht => hf t ht x)).trans
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have cap : (U.filter fun t => x ∈ P t).card ≤ d := by
        apply le_trans _ (through_card L d b j x)
        apply card_le_card
        intro t ht
        obtain ⟨ht,hit⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_range.mpr (hb _ ht).1,hit⟩
      exact_mod_cast cap
    have cap : (m:ℝ) ≤ 2*(d:ℝ)*(U.card:ℝ) := by exact_mod_cast cnt
    rw [abs_mul,abs_inv,abs_of_pos pos,unitCost,inv_mul_le_iff₀ pos,← mul_div_assoc,le_div_iff₀ posn]
    exact (mul_le_mul_of_nonneg_right total posn.le).trans
      ((mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)).trans (by exact le_of_eq (by ring)))
  · change ∑ x ∈ Ico a (a+m), ((U.card:ℝ)⁻¹ * ∑ t ∈ U, f t x) • R x = R j
    simp only [mul_smul, ← Finset.smul_sum, Finset.sum_smul]
    rw [sum_comm]
    have eq : ∑ t ∈ U, ∑ x ∈ Ico a (a+m), f t x • R x = (U.card:ℝ) • R j := by
      rw [sum_congr rfl e,sum_const,Nat.cast_smul_eq_nsmul]
    rw [eq,inv_smul_smul₀ pos.ne']

end
end LocalXII
