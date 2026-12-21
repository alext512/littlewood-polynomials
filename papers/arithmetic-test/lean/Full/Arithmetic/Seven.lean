import Arithmetic.GroupedOrder

/-! The classes modulo seven at length 48. The first six are
constant and exactly three have each sign. Every class modulo five
therefore contains both signs. -/
namespace Arithmetic.Examples
open Finset
noncomputable section

variable {n p i : ℕ} {u z : Obstruction.Word} {σ : ℤ}

theorem size_seven (hi : i < 7) : Obstruction.size 7 48 i = if i < 6 then 7 else 6 :=
  (show ∀ j : Fin 7, Obstruction.size 7 48 j = if j.val < 6 then 7 else 6 by decide) ⟨i,hi⟩

theorem size_five (hi : i < 5) : Obstruction.size 5 48 i = if i < 3 then 10 else 9 :=
  (show ∀ j : Fin 5, Obstruction.size 5 48 j = if j.val < 3 then 10 else 9 by decide) ⟨i,hi⟩

theorem meet_fibers {j : ℕ} (hi : i < 5) (hj : j < 7) :
    ∃ t, t ∈ Obstruction.fiber 5 48 i ∧ t ∈ Obstruction.fiber 7 48 j := by
  have hh : ∀ a : Fin 5, ∀ b : Fin 7, ∃ t : Fin 48, t.val%5=a.val ∧ t.val%7=b.val := by decide
  obtain ⟨t,ha,hb⟩ := hh ⟨i,hi⟩ ⟨j,hj⟩
  exact ⟨t,mem_filter.mpr ⟨mem_range.mpr t.isLt,ha⟩,mem_filter.mpr ⟨mem_range.mpr t.isLt,hb⟩⟩

theorem saturated (hu : Obstruction.Signs n u) (hs : σ = 1 ∨ σ = -1)
    (h : Obstruction.signed p n u i = (Obstruction.size p n i:ℤ)*σ) :
    ∀ j ∈ Obstruction.fiber p n i, u j = σ := by
  have h0 : ∑ j ∈ Obstruction.fiber p n i, (1-σ*u j) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_one,← mul_sum,← Obstruction.signed,h]
    change (Obstruction.size p n i:ℤ) - _ = _
    rcases hs with rfl|rfl <;> ring
  have hb : ∀ j ∈ Obstruction.fiber p n i, 0 ≤ 1 - σ*u j := by
    intro j hj
    rcases hu _ (mem_range.mp (mem_filter.mp hj).1) with e|e <;>
      rcases hs with rfl|rfl <;> rw [e] <;> decide
  intro j hj
  have he := (sum_eq_zero_iff_of_nonneg hb).mp h0 j hj
  rcases hs with rfl|rfl <;> linarith

theorem seven_first (ha : Obstruction.Allowed 7 48 1 1 z) (hi : i < 6) :
    z i = 1 ∨ z i = -1 := by
  have hp := ha.parity i (by omega)
  have hb := ha.bound i (by omega)
  rw [size_seven (by omega),if_pos hi] at hp hb
  norm_num at hp hb
  have := le_abs_self (z i)
  have := neg_le_abs (z i)
  omega

theorem seven_last (ha : Obstruction.Allowed 7 48 1 1 z) : z 6 = 0 := by
  have hb := ha.bound 6 (by decide)
  rw [size_seven (by decide),if_neg (by decide)] at hb
  norm_num at hb
  have := le_abs_self (z 6)
  have := neg_le_abs (z 6)
  omega

theorem seven_constant (hu : Obstruction.Signs 48 u)
    (hr : Obstruction.Reads 7 48 1 u z) (ha : Obstruction.Allowed 7 48 1 1 z) (hi : i < 6) :
    ∀ j ∈ Obstruction.fiber 7 48 i, u j = z i := by
  apply saturated hu (seven_first ha hi)
  rw [hr i (by omega),size_seven (by omega),if_pos hi]
  norm_num

theorem seven_counts (ha : Obstruction.Allowed 7 48 1 1 z) (hs : σ = 1 ∨ σ = -1) :
    ((range 6).filter fun i => z i = σ).card = 3 := by
  have he := ha.balance
  rw [show 7 = 6+1 by rfl,Finset.sum_range_succ,seven_last ha,add_zero] at he
  have hc : ∑ i ∈ range 6, (if z i = σ then (2:ℤ) else 0) = 6 := by
    calc
      _ = ∑ i ∈ range 6, (1+σ*z i) := by
        apply sum_congr rfl
        intro j hj
        rcases seven_first ha (mem_range.mp hj) with e|e <;>
          rcases hs with rfl|rfl <;> rw [e] <;> decide
      _ = _ := by rw [sum_add_distrib,← mul_sum,he]; norm_num
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hc
  omega

theorem both_signs (hu : Obstruction.Signs 48 u) (ho : Obstruction.Order 48 u 7)
    (hi : i < 5) (hs : σ = 1 ∨ σ = -1) :
    ∃ j ∈ Obstruction.fiber 5 48 i, u j = σ := by
  obtain ⟨z,hr,ha⟩ := Obstruction.necessary (p := 7) (s := 1) (r := 1)
    (by decide) (by decide) (by decide) (by decide) hu ho
  have hc := seven_counts ha hs
  obtain ⟨b,hb⟩ := card_pos.mp (by rw [hc]; decide :
    0 < ((range 6).filter fun i => z i = σ).card)
  obtain ⟨hl,he⟩ := mem_filter.mp hb
  have h := mem_range.mp hl
  obtain ⟨j,hj,hj'⟩ := meet_fibers hi (show b < 7 by omega)
  exact ⟨j,hj,(seven_constant hu hr ha h j hj').trans he⟩

end
end Arithmetic.Examples
