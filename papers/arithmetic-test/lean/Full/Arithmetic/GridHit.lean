import Arithmetic.GridClose

/-! Exact recovery on the published columns, with the extra degree at one. -/
namespace Arithmetic.Grid
open Finset Polynomial Fourier
noncomputable section

variable {m n k b : ℕ} {a : ℝ} {w : ℕ → ℝ} {H : ℤ[X]} {s : Finset ℕ}

theorem difference {R : Type} [CommRing R] {P : R[X]} (hp : P.natDegree < n)
    (w : ℕ → R) :
    wordPoly R n w - P = wordPoly R n (fun j => w j - P.coeff j) := by
  calc
    _ = wordPoly R n w - wordPoly R n P.coeff := by
      rw [word_of_coeff (by omega) (by omega : P.natDegree ≤ n-1)]
    _ = _ := by simp only [wordPoly,_root_.map_sub,sub_mul,sum_sub_distrib]

theorem hit_iff (hs : Roster m k s) (hH : H.natDegree < n) (f : Bits n) :
    Hit (table hs n) (restrictTo n H.coeff) f ↔
      tablePoly (orderPoly m k) (listPoly s) ∣ Obstruction.polynomial n (signs f) - H := by
  change _ ↔ _ ∣ wordPoly ℤ n (signs f) - H
  rw [← product_top hs,difference hH,integer_dvd hs]
  have h (t : Fin (rowCount m k s)) :
      Biased.output (table hs n) f t = Fourier.target (table hs n) (restrictTo n H.coeff) t ↔
      ∑ j ∈ range n, (signs f j - H.coeff j) * columns (labels hs t) j = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [Biased.output,Fourier.target,table,restrictTo,sub_mul,sum_sub_distrib,
      sub_eq_zero]
    have he (j : Fin n) : signs f j = Biased.sign (f j) := by simp [signs,Biased.sign]
    simp only [he]
  refine ⟨fun hx t => ?_,fun hx t => (h t).mpr (hx _)⟩
  obtain ⟨i,rfl⟩ := (labels hs).surjective t
  exact (h i).mp (hx i)

theorem folded_output (hs : Roster m k s) (f : Bits b) (t : Fin (rowCount m k s)) :
    Biased.output (folded hs b) f t = Biased.output (table hs (b+b)) (paired k f) t := by
  have he := paired_reflects k f
  rw [Biased.output,Biased.output]
  have hh (j : Fin (b+b)) : Biased.sign (paired k f j) = signs (paired k f) j := by
    simp [signs,Biased.sign]
  simp only [hh,table]
  rw [Fin.sum_univ_eq_sum_range (fun j => signs (paired k f) j * columns (labels hs t) j),
    sum_halves]
  apply sum_congr rfl
  intro i _
  rw [he _ (by omega),paired_sign,folded]
  ring

theorem folded_hit_iff (hs : Roster m k s) (hH : H.natDegree < b+b)
    (h : Mirror (b+b) k H.coeff) (f : Bits b) :
    Hit (folded hs b) (restrictTo b H.coeff) f ↔
      tablePoly (orderPoly m k) (listPoly s) ∣
        Obstruction.polynomial (b+b) (signs (paired k f)) - H := by
  rw [← hit_iff hs hH]
  simp only [Hit,folded_output,folded_target hs h]

end
end Arithmetic.Grid
