import F167.Probability
import F167.Cost
import F167.Mirrors

/-! Exact finite cardinalities. Both reflections are removed together in the unrestricted case. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open Arithmetic.Fourier Biased

variable {m : ℕ → ℕ} {n b D k : ℕ} {a : ℕ → ℤ} {w : ℕ → ℝ} {σ : ℤ}

namespace Guard
variable (h : Guard m n D)
include h

theorem plain_read {f : Bits n}
    (hf : f ∈ hits (plain n (base m)) (restrictTo n (wordPoly ℤ n a).coeff)) :
    f ∈ allWords (base m) n a := by
  have hn := h.np
  have hH := (word_degree n a).trans_lt (by omega : n-1 < n)
  exact mem_filter.mpr ⟨mem_univ _,(mem_hits.mp hf).dvd h.monic hH⟩

theorem count_neither (ho : ∀ i < n, Odd (a i))
    (hw : ∀ i < n, |w i| ≤ 1 - delta m n D) (he : agrees (base m) n a w) :
    Real.exp (n * delta m n D / 8) ≤ ((neither (base m) n a).card : ℝ) := by
  have hL : 0 < mesh (rankB m) n := by have := h.L_two; omega
  have ht : ∀ j, |restrictTo n w j| ≤ 1 - delta m n D := fun j => hw _ j.isLt
  refine count_bound hL h.delta_pos ht (h.plain_mass ho hw he) ?_ h.count_cost
  refine (two_reflections h.delta_pos.le ht _ ?_).trans h.mass_cost
  intro f hf
  obtain ⟨hh,hx⟩ := mem_sdiff.mp hf
  by_contra hn
  exact hx (mem_filter.mpr ⟨h.plain_read hh, not_or.mp hn⟩)

theorem count_unrestricted (ho : ∀ i < n, Odd (a i))
    (hw : ∀ i < n, |w i| ≤ 1 - delta m n D) (he : agrees (base m) n a w) :
    Real.exp (n * delta m n D / 8) ≤ ((allWords (base m) n a).card : ℝ) :=
  (h.count_neither ho hw he).trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

end Guard

theorem Guard.count_paired (h : Guard m (b+b) D) (ho : ∀ i < b+b, Odd (a i))
    (hw : ∀ i < b+b, |w i| ≤ 1 - delta m (b+b) D) (he : agrees (base m) (b+b) a w)
    (ha : Mirror (b+b) k a) (hv : Reflects (b+b) k w) :
    Real.exp (↑(b+b:ℕ) * delta m (b+b) D / 8) ≤
      ((F167.fixed (base m) (b+b) a ((-1:ℤ)^k)).card : ℝ) := by
  have hL : 0 < mesh (rankB m) (b+b) := by have := h.L_two; omega
  have ht : ∀ j, |restrictTo b w j| ≤ 1 - delta m (b+b) D := fun j => hw _ (by omega)
  have hc := count_all hL h.delta_pos ht (h.fixed_mass ho hw he ha hv) h.fold_cost
  refine hc.trans (Nat.cast_le.mpr (card_le_card_of_injOn (paired k) ?_ (paired_inj k).injOn))
  intro f hf
  have hn := h.np
  have hH := (word_degree (b+b) a).trans_lt (by omega : b+b-1 < b+b)
  have hd := (mem_hits.mp hf).fold_dvd h.monic hH (mirror_word ha)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,paired_reflects k f⟩

theorem Guard.count_fixed (h : Guard m n D) (ho : ∀ i < n, Odd (a i))
    (hw : ∀ i < n, |w i| ≤ 1 - delta m n D) (he : agrees (base m) n a w)
    (hn : Even n) (hs : σ = 1 ∨ σ = -1)
    (ha : reflects n σ a) (hv : reflects n (σ:ℝ) w) :
    Real.exp (n * delta m n D / 8) ≤ ((F167.fixed (base m) n a σ).card : ℝ) := by
  obtain ⟨b,rfl⟩ := hn
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, σ = (-1:ℤ)^k := by
    rcases hs with rfl|rfl
    · exact ⟨0,(pow_zero _).symm⟩
    · exact ⟨1,(pow_one _).symm⟩
  rw [Int.cast_pow,Int.cast_neg,Int.cast_one] at hv
  exact h.count_paired ho hw he (k:=k) ha hv

end
end F167
