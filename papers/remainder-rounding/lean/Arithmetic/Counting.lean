import Arithmetic.Modes
import Arithmetic.Decisions

/-! Exact classwise counting from close-mode control and a matching
strengthened lift. No symmetry on the original witness to the box is used. -/
namespace Arithmetic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {b n k L : ℕ} {S T P V G H : ℤ[X]} {w : ℕ → ℝ} {B δ Z : ℝ} {r : Bool}

structure Prepared (n k : ℕ) (r : Bool) (P V G T H : ℤ[X]) (w : ℕ → ℝ) (δ : ℝ) : Prop where
  lift : Lift n k r P V G H
  next : ¬ (X-1)^(k+1) ∣ H
  small : ∀ i < n, |w i| ≤ 1 - δ
  reflected : r = true → Reflects n k w
  matched : T.map toReal ∣ wordPoly ℝ n w - H.map toReal

namespace Fourier
open Biased

structure Budget (n : ℕ) (S : ℤ[X]) (L : ℕ) (B : ℝ) : Prop where
  base : 2 ≤ L
  rank : 0 < S.natDegree
  columns : ∀ t, 2 * ∑ j, |plain n S j t| < (L:ℤ)
  one : 1 ≤ B
  size : S.natDegree * Real.log L ≤ B

theorem Budget.fold (h : Budget (b+b) S L B) (k : ℕ) :
    ∀ t, 2 * ∑ j, |foldTable b k S j t| < (L:ℤ) := by
  intro t
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (h.columns t)
  change _ ≤ ∑ j : Fin (b+b), |coord S j t|
  rw [Fin.sum_univ_eq_sum_range (fun j => |coord S j t|),sum_halves]
  apply sum_le_sum
  intro j _
  rw [foldTable]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg_one_pow,one_mul]

theorem fold_match (hp : S.Monic) (hH : H.natDegree < b+b)
    (hr : Mirror (b+b) k H.coeff) (hw : Reflects (b+b) k w)
    (hd : S.map toReal ∣ wordPoly ℝ (b+b) w - H.map toReal)
    (i : Fin S.natDegree) :
    (target (foldTable b k S) (restrictTo b H.coeff) i : ℝ) =
      ∑ j : Fin b, w j * ((foldTable b k S j i:ℤ):ℝ) := by
  rw [target_fold _ _ hr,target_match hp hH hd]
  simp only [plain]
  rw [Fin.sum_univ_eq_sum_range (fun j => w j * ((coord S j i:ℤ) : ℝ)),sum_halves]
  apply sum_congr rfl
  intro j _
  rw [hw _ (by omega),foldTable,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  ring

theorem plain_prob (hn : 0 < n) (hp : S.Monic) (hδ : 0 < δ)
    (hb : Budget n S L B) (hc : Close n S T B δ)
    (hst : S ∣ T) (h : Prepared n k false P V G T H w δ) :
    1/2 * ((L:ℝ)^S.natDegree)⁻¹ ≤
      ∑ f ∈ hits (plain n S) (restrictTo n H.coeff), weight (restrictTo n w) f := by
  have hH := h.lift.1.trans_lt (show n-1 < n by omega)
  have he := (Polynomial.map_dvd toReal hst).trans h.matched
  have hw : bounded (restrictTo n w) := fun j => (h.small j j.isLt).trans (sub_le_self _ hδ.le)
  have hl := target_budget (w := restrictTo n w) (target_match hp hH he) hw hb.columns
  exact hit_probability hb.base hb.rank hl hδ (fun j => h.small j j.isLt)
    (fun j => h.lift.odd j.isLt) hb.one hb.size (mode_plain hp hH h.matched hc)

theorem fold_prob (hn : 0 < b+b) (hp : S.Monic)
    (hr : S.reverse = C ((-1:ℤ)^(k+1)) * S) (hδ : 0 < δ)
    (hb : Budget (b+b) S L B) (hc : Close (b+b) S T B δ)
    (hst : S ∣ T) (h : Prepared (b+b) k true P V G T H w δ) :
    1/2 * ((L:ℝ)^S.natDegree)⁻¹ ≤
      ∑ f ∈ hits (foldTable b k S) (restrictTo b H.coeff), weight (restrictTo b w) f := by
  have hH := h.lift.1.trans_lt (show b+b-1 < b+b by omega)
  have hm := h.lift.meets hn rfl
  have he := (Polynomial.map_dvd toReal hst).trans h.matched
  have hw : bounded (restrictTo b w) := fun j =>
    (h.small j (by omega)).trans (sub_le_self _ hδ.le)
  have hl := target_budget (w := restrictTo b w)
    (fold_match hp hH hm (h.reflected rfl) he) hw (hb.fold k)
  exact hit_probability hb.base hb.rank hl hδ (fun j => h.small j (by omega))
    (fun j => h.lift.odd (by omega)) hb.one hb.size
    (mode_folded hp hr hH hm (h.reflected rfl) h.matched hc)

theorem exact_count (hn : 0 < b+b) (hp : P.Monic) (hv : V.Monic)
    (hr : P.reverse = C ((-1:ℤ)^k) * P) (hrev : V.reverse = V) (hk : (X-1)^k ∣ P)
    (hδ : 0 < δ) (hz : 0 ≤ Z)
    (hb : Budget (b+b) (tablePoly P V) L B)
    (hc : Close (b+b) (tablePoly P V) T B δ) (hst : tablePoly P V ∣ T)
    (hcost : Real.log 4 + (tablePoly P V).natDegree * Real.log L + Z ≤ δ * b / 2)
    (h : Prepared (b+b) k r P V G T H w δ) :
    Real.exp Z ≤ ((univ.filter (Witness (b+b) k r P V G)).card : ℝ) := by
  have hS := table_monic hp hv
  have hH := h.lift.1.trans_lt (show b+b-1 < b+b by omega)
  have hL : 0 < L := by have := hb.base; omega
  cases r
  · have hprob := plain_prob hn hS hδ hb hc hst h
    have hc' := count_asymmetric hL hδ (w := restrictTo (b+b) w)
      (fun j => h.small j j.isLt) hprob hz hcost k
    refine hc'.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro f hf
    obtain ⟨he,hf⟩ := mem_asymmetric.mp hf
    have hd := (mem_hits.mp he).dvd hS hH
    exact mem_filter.mpr ⟨mem_univ _,h.lift.readout hk h.next hd (by simp [hf])⟩
  · have hprob := fold_prob hn hS (table_reciprocal hr hrev) hδ hb hc hst h
    have hc' := count_all hL hδ (w := restrictTo b w)
      (fun j => h.small j (by omega)) hprob hcost
    refine hc'.trans (Nat.cast_le.mpr (card_le_card_of_injOn (paired k) ?_ (paired_inj k).injOn))
    intro f hf
    have hd := (mem_hits.mp hf).fold_dvd hS hH (h.lift.meets hn rfl)
    exact mem_filter.mpr ⟨mem_univ _,h.lift.readout hk h.next hd (by simp [paired_reflects])⟩

end Fourier
end
end Arithmetic
