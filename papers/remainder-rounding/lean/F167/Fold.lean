import F167.Target

/-! Generalize Paper VI’s Arithmetic.Modes to an arbitrary fold sign k with independent reversal exponent l. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open Arithmetic.Fourier Biased

variable {b n k l L : ℕ} {P T H : ℤ[X]} {B δ : ℝ} {w : ℕ → ℝ}

theorem signed_reverse {u : ℕ → ℝ} (hu : Recurs n (P.map toReal) u) (hp : P.Monic)
    (hr : P.reverse = C ((-1:ℤ)^l) * P) (k : ℕ) :
    Recurs n (P.map toReal) (reflectSeq n k u) := by
  have hm := hu.mirror hp hr
  rcases neg_one_pow_eq_or ℝ k with h|h
  · exact hm.congr fun i _ => by simp [reflectSeq,h]
  · exact hm.neg.congr fun i _ => by simp [reflectSeq,h]

theorem fold_recurs (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^l) * P)
    (a : Mode P.natDegree L) (b : ℕ) :
    Recurs (b+b) (P.map toReal)
      (joinHalf k (Fourier.row (foldTable b k P) a) -
        Symmetry.liftZ (joinHalf k (rnd (foldTable b k P) a))) := by
  let f := phase P a
  let A := foldTable b k P
  have hu := phase_recurs hp (b+b) a
  refine (hu.add (signed_reverse hu hp hr k)).congr ?_
  have h (i : Fin b) : f i + (-1:ℝ)^k * f (b+b-1-i) =
      Fourier.row A a i - (rnd A a i : ℝ) := by
    rw [Fourier.row,Biased.residual,add_sub_cancel_right]
    exact (folded_phase P a k i).symm
  intro j hj
  change f j + (-1:ℝ)^k * f (b+b-1-j) =
    joinHalf k (Fourier.row A a) j - ((joinHalf k (rnd A a) j:ℤ):ℝ)
  by_cases he : j < b
  · rw [joinHalf,dif_pos he,joinHalf,dif_pos he]
    exact h ⟨j,he⟩
  let i : Fin b := ⟨b+b-1-j,by omega⟩
  have hi : b+b-1-i.val = j := by dsimp [i]; omega
  rw [joinHalf,dif_neg he,joinHalf,dif_neg he]
  change _ = (-1:ℝ)^k * extendTo (Fourier.row A a) i -
    (((-1:ℤ)^k * extendTo (rnd A a) i:ℤ) : ℝ)
  rw [extendTo_fin,extendTo_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    ← mul_sub,← h,hi,mul_add,← mul_assoc,sign_sq,one_mul,add_comm]

theorem mode_fixed (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^l) * P)
    (hH : H.natDegree < b+b) (hM : Mirror (b+b) k H.coeff)
    (hw : Reflects (b+b) k w)
    (hd : T.map toReal ∣ wordPoly ℝ (b+b) w - H.map toReal)
    (hc : Close (b+b) P T B δ)
    (a : Mode P.natDegree L) (h : ∑ j, Fourier.row (foldTable b k P) a j ^ 2 ≤ B / δ) :
    (∀ j, |Fourier.row (foldTable b k P) a j| ≤ 1 / (512 * B)) ∧
      ∑ j : Fin b, w j * Fourier.row (foldTable b k P) a j =
        ∑ j : Fin b, (H.coeff j : ℝ) * Fourier.row (foldTable b k P) a j := by
  let u := Fourier.row (foldTable b k P) a
  have he : (∑ i ∈ range (b+b), (joinHalf k u i)^2) ≤ 2 * (B / δ) := by
    rw [sum_join_sq]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨h1,h2⟩ := hc _ _ (fold_recurs hp hr a b) (join_bound k (row_bound _ _)) he
  refine ⟨fun j => by simpa only [join_first] using h1 j (by omega),?_⟩
  have e := recurs_match hH hd h2
  rw [sum_reflects hw (join_reflects k u),
    sum_reflects ((reflects_iff _).mpr hM).cast (join_reflects k u)] at e
  simpa only [join_first,u] using mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

end
end F167
