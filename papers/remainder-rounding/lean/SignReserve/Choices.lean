import SignReserve.Stride
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SignReserve
open Finset Polynomial
noncomputable section

def through (L : ℤ[X]) (d n j x : ℕ) :=
  (range (count d n)).filter fun t => x ∈ sites L d n j t

def choices (L : ℤ[X]) (d n j : ℕ) (B : Finset ℕ) :=
  range (count d n) \ B.biUnion (through L d n j)

variable {L : ℤ[X]} {d n j x t : ℕ} {B : Finset ℕ}

theorem through_card (L : ℤ[X]) (d n j x : ℕ) : (through L d n j x).card ≤ d := by
  let f (i : ℕ) := (range (count d n)).filter fun t => hit d n j t i = x
  have U : through L d n j x ⊆ (active L d n j).biUnion f := by
    intro t ht
    obtain ⟨le,mem⟩ := mem_filter.mp ht
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨le,eq⟩⟩
  have cap (i : ℕ) (hi : i ∈ active L d n j) : (f i).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ia,ea⟩ := mem_filter.mp ha
    obtain ⟨ib,eb⟩ := mem_filter.mp hb
    exact hit_stride (mem_erase.mp (mem_filter.mp hi).1).1
      (mem_range.mp ia) (mem_range.mp ib) (ea.trans eb.symm)
  exact (card_le_card U).trans ((card_biUnion_le_card_mul _ _ 1 cap).trans
    (by rw [mul_one]; exact active_bound _ _ _ _))

theorem chosen (ht : t ∈ choices L d n j B) :
    t < count d n ∧ Disjoint (sites L d n j t) B := by
  obtain ⟨mem,avoid⟩ := mem_sdiff.mp ht
  exact ⟨mem_range.mp mem, disjoint_left.mpr fun x hx xb =>
    avoid (mem_biUnion.mpr ⟨x,xb,mem_filter.mpr ⟨mem,hx⟩⟩)⟩

theorem choice_hits (L : ℤ[X]) (d n j x : ℕ) (B : Finset ℕ) :
    ((choices L d n j B).filter fun t => x ∈ sites L d n j t).card ≤ d := by
  apply le_trans _ (through_card L d n j x)
  apply card_le_card
  intro t ht
  obtain ⟨mem,hx⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨(mem_sdiff.mp mem).1,hx⟩

theorem choice_count (hd : 0 < d) (size : 16*d^2*(B.card+1) ≤ n)
    (L : ℤ[X]) (j : ℕ) : n ≤ 8*d*(choices L d n j B).card := by
  have bad := card_biUnion_le_card_mul B (through L d n j) d
    (fun x _ => through_card _ _ _ _ _)
  have miss : count d n ≤ (choices L d n j B).card + B.card*d := by
    rw [← card_range (count d n)]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left bad _)
  have lose : n ≤ 2*d*(count d n+1) := by
    have e : n-1 < 2*d*(count d n+1) :=
      Nat.lt_mul_div_succ (n-1) (show 0 < 2*d by positivity)
    omega
  have full := lose.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right miss 1))
  have aux : 2*d * (B.card*d+1) ≤ 2*d^2*(B.card+1) := by
    calc
      _ ≤ 2*d*(B.card*d+d) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hd _)
      _ = _ := by ring
  linarith

theorem choice_exists (hd : 0 < d) (size : 16*d^2*(B.card+1) ≤ n)
    (L : ℤ[X]) (j : ℕ) : (choices L d n j B).Nonempty := by
  by_contra no
  have zero := not_nonempty_iff_eq_empty.mp no
  have h := choice_count hd size L j
  rw [zero,card_empty,mul_zero] at h
  have pos : 0 < 16*d^2*(B.card+1) := by positivity
  omega

end
end SignReserve
