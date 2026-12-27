import Arithmetic.Fold
import Symmetry.Sampling

/-! Local hypotheses needed by the Fourier argument. The centering in the
second half is chosen by reflection, including at a possible tie. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {b n k L : ℕ} {P T H : ℤ[X]} {B δ : ℝ} {w : ℕ → ℝ}

def Close (n : ℕ) (P T : ℤ[X]) (B δ : ℝ) : Prop :=
  ∀ (u : ℕ → ℝ) (g : ℕ → ℤ),
    Recurs n (P.map toReal) (u - Symmetry.liftZ g) →
    (∀ i < n, |u i| ≤ 1/2) → (∑ i ∈ range n, (u i)^2) ≤ 2 * (B/δ) →
    (∀ i < n, |u i| ≤ 1 / (512*B)) ∧ Recurs n (T.map toReal) u

theorem Recurs.neg {R : Type} [CommRing R] {P : R[X]} {u : ℕ → R}
    (hu : Recurs n P u) : Recurs n P (-u) := by
  intro i hi
  rw [map_neg,Pi.neg_apply,hu _ hi,neg_zero]

theorem Recurs.reflect_prev {R : Type} [CommRing R] [IsDomain R]
    {P : R[X]} {u : ℕ → R} (hu : Recurs n P u)
    (hp : P.reverse = C ((-1:R)^(k+1)) * P) : Recurs n P (reflectSeq n k u) := by
  have he : reflectSeq n k u = -reflectSeq n (k+1) u := by
    funext j
    rw [Pi.neg_apply,reflectSeq,reflectSeq,pow_succ,mul_neg_one,neg_mul,neg_neg]
  rw [he]
  exact (hu.reflect hp).neg

theorem join_bound (k : ℕ) {u : Fin b → ℝ} (h : ∀ i, |u i| ≤ B) :
    ∀ j < b+b, |joinHalf k u j| ≤ B := by
  intro j hj
  by_cases he : j < b
  · rw [joinHalf,dif_pos he]
    exact h _
  · rw [joinHalf,dif_neg he,abs_mul,abs_neg_one_pow,one_mul,Fourier.extendTo,
      dif_pos (show b+b-1-j < b by omega)]
    exact h _

namespace Fourier
open Biased

theorem folded_phase (P : ℤ[X]) (a : Mode P.natDegree L) (k : ℕ) (i : Fin b) :
    phaseRow (foldTable b k P) a i =
      phase P a i + (-1:ℝ)^k * phase P a (b+b-1-i) := by
  simp only [phaseRow,foldTable,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,mul_add,sum_add_distrib,phase]
  rw [mul_left_comm ((-1:ℝ)^k) (2/(L:ℝ)),add_right_inj]
  apply congrArg ((2/(L:ℝ)) * ·)
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem unfold_recurs (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^(k+1)) * P)
    (a : Mode P.natDegree L) (b : ℕ) :
    Recurs (b+b) (P.map toReal)
      (joinHalf k (row (foldTable b k P) a) -
        Symmetry.liftZ (joinHalf k (rnd (foldTable b k P) a))) := by
  let f := phase P a
  let A := foldTable b k P
  have hu := phase_recurs hp (b+b) a
  refine (hu.add (hu.reflect_prev (cast_reverse hp hr))).congr ?_
  have h (i : Fin b) : f i + (-1:ℝ)^k * f (b+b-1-i) =
      row A a i - (rnd A a i : ℝ) := by
    rw [row,Biased.residual,add_sub_cancel_right]
    exact (folded_phase P a k i).symm
  intro j hj
  change f j + (-1:ℝ)^k * f (b+b-1-j) =
    joinHalf k (row A a) j - ((joinHalf k (rnd A a) j:ℤ):ℝ)
  by_cases he : j < b
  · rw [joinHalf,dif_pos he,joinHalf,dif_pos he]
    exact h ⟨j,he⟩
  let i : Fin b := ⟨b+b-1-j,by omega⟩
  have hi : b+b-1-i.val = j := by dsimp [i]; omega
  rw [joinHalf,dif_neg he,joinHalf,dif_neg he]
  change _ = (-1:ℝ)^k * extendTo (row A a) i -
    (((-1:ℤ)^k * extendTo (rnd A a) i:ℤ) : ℝ)
  rw [extendTo_fin,extendTo_fin,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    ← mul_sub,← h,hi,mul_add,← mul_assoc,sign_sq,one_mul,add_comm]

theorem mode_plain (hp : P.Monic) (hH : H.natDegree < n)
    (hd : T.map toReal ∣ wordPoly ℝ n w - H.map toReal)
    (hc : Close n P T B δ)
    (a : Mode P.natDegree L) (h : ∑ j, row (plain n P) a j ^ 2 ≤ B / δ) :
    (∀ j, |row (plain n P) a j| ≤ 1 / (512 * B)) ∧
      ∑ j : Fin n, w j * row (plain n P) a j =
        ∑ j : Fin n, (H.coeff j : ℝ) * row (plain n P) a j := by
  let u := row (plain n P) a
  let g := rnd (plain n P) a
  have hr : Recurs n (P.map toReal) (extendTo u - Symmetry.liftZ (extendTo g)) := by
    apply (phase_recurs hp n a).congr
    intro i hi
    change phase P a i = extendTo u i - ((extendTo g i : ℤ) : ℝ)
    rw [extendTo,dif_pos hi,extendTo,dif_pos hi]
    simp only [u,row,Biased.residual,g,add_sub_cancel_right]
    rfl
  have hs : ∀ i < n, |extendTo u i| ≤ 1/2 := by
    intro i hi
    rw [extendTo,dif_pos hi]
    exact row_bound _ _ _
  have he : (∑ i ∈ range n, (extendTo u i)^2) ≤ 2 * (B / δ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [extendTo_fin,u]
    exact h.trans (by linarith [show 0 ≤ ∑ j, row (plain n P) a j ^ 2 by positivity])
  obtain ⟨h1,h2⟩ := hc _ _ hr hs he
  refine ⟨fun j => by simpa [u] using h1 j j.isLt,?_⟩
  have e := recurs_match hH hd h2
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at e
  simpa only [extendTo_fin,u] using e

theorem mode_folded (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^(k+1)) * P)
    (hH : H.natDegree < b+b) (hM : Mirror (b+b) k H.coeff)
    (hw : Reflects (b+b) k w)
    (hd : T.map toReal ∣ wordPoly ℝ (b+b) w - H.map toReal)
    (hc : Close (b+b) P T B δ)
    (a : Mode P.natDegree L) (h : ∑ j, row (foldTable b k P) a j ^ 2 ≤ B / δ) :
    (∀ j, |row (foldTable b k P) a j| ≤ 1 / (512 * B)) ∧
      ∑ j : Fin b, w j * row (foldTable b k P) a j =
        ∑ j : Fin b, (H.coeff j : ℝ) * row (foldTable b k P) a j := by
  let u := row (foldTable b k P) a
  have he : (∑ i ∈ range (b+b), (joinHalf k u i)^2) ≤ 2 * (B / δ) := by
    rw [sum_join_sq]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  obtain ⟨h1,h2⟩ := hc _ _ (unfold_recurs hp hr a b) (join_bound k (row_bound _ _)) he
  refine ⟨fun j => by simpa only [join_first] using h1 j (by omega),?_⟩
  have e := recurs_match hH hd h2
  rw [sum_reflects hw (join_reflects k u),
    sum_reflects ((reflects_iff _).mpr hM).cast (join_reflects k u)] at e
  simpa only [join_first,u] using mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e

end Fourier
end
end Arithmetic
