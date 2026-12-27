import F167.Rigidity
import F167.Fold

/-! A single positive mass estimate in each convention, with the original odd integral representative. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open Arithmetic.Fourier Biased

variable {m : ℕ → ℕ} {n b D k : ℕ} {a : ℕ → ℤ} {w : ℕ → ℝ}

theorem mirror_word (ha : Mirror n k a) :
    Mirror n k (wordPoly ℤ n a).coeff := by
  intro i hi
  rw [word_coeff _ hi,word_coeff _ (show n-1-i < n by omega)]
  exact ha i hi

theorem Guard.plain_mass (h : Guard m n D) (ho : ∀ i < n, Odd (a i))
    (hw : ∀ i < n, |w i| ≤ 1 - delta m n D) (he : agrees (base m) n a w) :
    1/2 * ((mesh (rankB m) n:ℝ)^(rankB m))⁻¹ ≤
      ∑ f ∈ hits (plain n (base m)) (restrictTo n (wordPoly ℤ n a).coeff),
        weight (restrictTo n w) f := by
  have hn := h.np
  have hH := (word_degree n a).trans_lt (by omega : n-1 < n)
  have hv : bounded (restrictTo n w) := fun i =>
    (hw _ i.isLt).trans (sub_le_self _ h.delta_pos.le)
  unfold agrees at he
  have hb := h.budget
  have ht := target_budget (w:=restrictTo n w) (target_match h.monic hH he) hv hb.columns
  have odd : ∀ j, Odd (restrictTo n (wordPoly ℤ n a).coeff j) := by
    intro j
    simpa only [restrictTo,word_coeff a j.isLt] using ho j j.isLt
  exact hit_probability hb.base hb.rank ht h.delta_pos (fun j => hw _ j.isLt)
    odd hb.one hb.size (mode_plain h.monic hH he h.closes)

theorem Guard.fixed_mass (h : Guard m (b+b) D) (ho : ∀ i < b+b, Odd (a i))
    (hw : ∀ i < b+b, |w i| ≤ 1 - delta m (b+b) D) (he : agrees (base m) (b+b) a w)
    (ha : Mirror (b+b) k a) (hv : Reflects (b+b) k w) :
    1/2 * ((mesh (rankB m) (b+b):ℝ)^(rankB m))⁻¹ ≤
      ∑ f ∈ hits (foldTable b k (base m)) (restrictTo b (wordPoly ℤ (b+b) a).coeff),
        weight (restrictTo b w) f := by
  have hn := h.np
  have hH := (word_degree (b+b) a).trans_lt (by omega : b+b-1 < b+b)
  have hb := h.budget
  have hm := mirror_word ha
  have hbw : bounded (restrictTo b w) := fun i =>
    (hw _ (by omega)).trans (sub_le_self _ h.delta_pos.le)
  unfold agrees at he
  have ht := target_budget (w:=restrictTo b w)
    (fold_match h.monic hH hm hv he) hbw (hb.fold k)
  have odd : ∀ j, Odd (restrictTo b (wordPoly ℤ (b+b) a).coeff j) := by
    intro j
    have hh : j.val < b+b := by omega
    simpa only [restrictTo,word_coeff a hh] using ho j hh
  exact hit_probability hb.base hb.rank ht h.delta_pos (fun j => hw _ (by omega))
    odd hb.one hb.size (mode_fixed h.monic h.reciprocal hH hm hv he h.closes)

end
end F167
