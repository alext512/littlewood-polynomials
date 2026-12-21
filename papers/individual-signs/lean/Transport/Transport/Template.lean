import Transport.Transfer
import Mathlib.Data.Nat.Choose.Sum

/-! Specialization to one translated template per bad digit list.
No template or indexing is produced here. -/
namespace Transport

open Finset

variable {d n k t : ℕ} {Y G : Type*}

def rawMoment (a : Fin t → ℤ) (h : ℕ) : ℤ :=
  ∑ j, a j * indices j ^ h

theorem translated (a : Fin t → ℤ) (q : ℤ) (h : ℕ) :
    (∑ j, a j * (indices j + q) ^ h) =
      ∑ m ∈ range (h + 1), rawMoment a m * q ^ (h - m) * ↑(h.choose m) := by
  simp only [add_pow, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  simp only [rawMoment, sum_mul, mul_assoc]

theorem first_translated (a : Fin t → ℤ) (q : ℤ) (h : ℕ)
    (hz : ∀ i < h, rawMoment a i = 0) :
    (∑ j, a j * (indices j + q) ^ h) = rawMoment a h := by
  rw [translated, sum_range_succ]
  have zero : ∑ m ∈ range h, rawMoment a m * q ^ (h - m) * ↑(h.choose m) = (0 : ℤ) := by
    apply sum_eq_zero
    intro m hm
    simp only [hz m (mem_range.mp hm), zero_mul]
  simp [zero]

/-- There is one full copy of the template for each bad list. -/
structure CopiesOf (D : Layout (Y × Fin t) G d) (a : Fin t → ℤ) (q : Y → ℤ) : Prop where
  entry : ∀ y j, D.A (y, j) = a j
  site : ∀ y j, D.source (y, j) = indices j + q y

variable {D : Layout (Y × Fin t) G d} {a : Fin t → ℤ} {q : Y → ℤ}

theorem first_plus (e : Indexing D n) (hc : CopiesOf D a q) (w : G → ℤ)
    (y : Y) (j : Fin t) (hj : indices j = 0) (hy : q y = 0) (ha : a j = 1)
    (i : Fin n) (hi : indices i = 0) : word e w i = 1 := by
  have he : e.number (.inl (y, j)) = i := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    change indices (e.number (.inl (y, j))) = indices i
    rw [← e.location, hi]
    change D.source (y, j) = _
    rw [hc.site, hj, hy, zero_add]
  rw [← he, word_at, source_sign, hc.entry, ha]
  rfl

variable [Fintype Y] [Fintype G]

theorem template_moments (hd : Fits D) (hc : CopiesOf D a q)
    (e : Indexing D n) (hk : k + 1 < d.choose 2) {h : ℕ} (hh : h ≤ k + 1) :
    rawMoment (word e (orient D)) h = ∑ y, ∑ j, a j * (indices j + q y) ^ h := by
  rw [rawMoment, reindexed, (simultaneous hd hk).2.2 h hh, Fintype.sum_prod_type]
  simp only [hc.entry, hc.site]

theorem through_leading (hd : Fits D) (hc : CopiesOf D a q)
    (e : Indexing D n) (hk : k + 1 < d.choose 2)
    (hz : ∀ i < k + 1, rawMoment a i = 0) {h : ℕ} (hh : h ≤ k + 1) :
    rawMoment (word e (orient D)) h = (Fintype.card Y : ℤ) * rawMoment a h := by
  rw [template_moments hd hc e hk hh]
  have ht (y : Y) := first_translated a (q y) h (fun i l => hz i (lt_of_lt_of_le l hh))
  simp only [ht, sum_const, card_univ, nsmul_eq_mul]

/-- The nonempty family of copies preserves exact order in the moment convention.
The hypotheses explicitly include the order of the input template. -/
theorem template_exact [Nonempty Y] (hd : Fits D) (hc : CopiesOf D a q)
    (e : Indexing D n) (hk : k + 1 < d.choose 2)
    (hz : ∀ i < k + 1, rawMoment a i = 0) (hn : rawMoment a (k+1) ≠ 0) :
    (∀ i, Sign (word e (orient D) i)) ∧
    (∀ h < k+1, rawMoment (word e (orient D)) h = 0) ∧
    rawMoment (word e (orient D)) (k+1) ≠ 0 := by
  refine ⟨fun i => (simultaneous hd hk).2.1 (e.number.symm i), ?_, ?_⟩
  · intro h hh
    rw [through_leading hd hc e hk hz hh.le, hz h hh, mul_zero]
  · rw [through_leading hd hc e hk hz le_rfl]
    have hp : 0 < Fintype.card Y := Fintype.card_pos
    exact mul_ne_zero (by omega) hn

end Transport
