import SignReserve.Scan
import SignReserve.Minor

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {r n d : ℕ} {V : ℕ → ZV r} {A : Fin r → Fin n}

def scoreZ (V : ℕ → ZV r) (A : Fin r → Fin n) : ℤ :=
  |(Matrix.of (fun i j => V (A i) j)).det|

theorem cast_score (V : ℕ → ZV r) (A : Fin r → Fin n) :
    (scoreZ V A : ℝ) = volume V A := by
  rw [scoreZ,Int.cast_abs,Int.cast_det]
  rfl

theorem swapLoop_ok {score : (Fin r → Fin n) → ℤ}
    (correct : ∀ B, score B = scoreZ V B)
    (m : ℕ) (pos : 0 < volume V A)
    (dom : ∀ B : Fin r → Fin n, volume V B ≤ 2^m * volume V A) :
    Spanner V (swapLoop score m A) := by
  have cmp (A : Fin r → Fin n) (p : Fin r × Fin n) :
      2 * score A < score (exchange A p) ↔
      2 * volume V A < volume V (exchange A p) := by
    rw [correct,correct,←cast_score,←cast_score]
    norm_cast
  induction m generalizing A with
  | zero =>
    rw [swapLoop]
    refine ⟨pos, fun i j => (dom _).trans ?_⟩
    rw [pow_zero,one_mul]
    linarith
  | succ m ih =>
    rw [swapLoop]
    cases eq : improves score A with
    | none =>
      refine ⟨pos,fun i j => le_of_not_gt (fun better => ?_)⟩
      exact scan_none eq (i,j) (in_swaps i j) ((cmp A (i,j)).mpr better)
    | some p =>
      have better := (cmp A p).mp (scan_some eq).2
      refine ih (lt_trans (by linarith) better) (fun B => (dom B).trans ?_)
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left better.le (by positivity)

variable {L G : ℤ[X]}

theorem search (g : GcdOf L d G) (h : Signed L d) (size : G.natDegree ≤ n) :
    Spanner (column G) (swapLoop (scoreZ (column G))
      (volBits d G.natDegree n) (firstSites size)) := by
  apply swapLoop_ok (fun _ => rfl)
  · rw [first_volume g]; exact zero_lt_one
  · intro B
    rw [first_volume g,mul_one]
    exact volume_bound g h B

end
end SignReserve
