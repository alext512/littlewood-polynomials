import Arithmetic.GridTable

/-! Matching the strengthened polynomial remainder implies matching on
the published columns and on the complete enlarged span. -/
namespace Arithmetic.Grid
open Finset Polynomial Fourier
noncomputable section

variable {m n k b : ℕ} {a : ℝ} {s : Finset ℕ}
variable {w : ℕ → ℝ} {H : ℤ[X]}

theorem match_dot {T : ℤ[X]} {u : ℕ → ℝ} (hH : H.natDegree < n)
    (hd : T.map toReal ∣ wordPoly ℝ n w - H.map toReal)
    (hu : Recurs n (T.map toReal) u) :
    ∑ j ∈ range n, u j * (w j - H.coeff j) = 0 := by
  simp only [mul_sub,sum_sub_distrib]
  simp only [mul_comm (u _)]
  exact sub_eq_zero.mpr (recurs_match hH hd hu)

theorem column_recurs (hs : Roster m k s) (t : Row m k (k+1) s) (n : ℕ) :
    Recurs n ((tablePoly (orderPoly m k) (listPoly s)).map toReal)
      (fun j => (columns t j:ℝ)) := by
  classical
  rw [← product_top hs,columns_recurs hs]
  refine ⟨fun i => if t = i then 1 else 0,fun j _ => ?_⟩
  simp

theorem table_matches (hs : Roster m k s) (hH : H.natDegree < n)
    (hd : (tablePoly (orderPoly m k) (listPoly s)).map toReal ∣
      wordPoly ℝ n w - H.map toReal) :
    LocalFourier.Matches (table hs n) (restrictTo n H.coeff) (restrictTo n w) := by
  intro t
  have he := recurs_match hH hd (column_recurs hs (labels hs t) n)
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at he
  rw [Fourier.target,Int.cast_sum]
  simp only [table,restrictTo,Int.cast_mul]
  exact he.symm

theorem folded_target (hs : Roster m k s) (h : Mirror (b+b) k H.coeff)
    (t : Fin (rowCount m k s)) :
    Fourier.target (folded hs b) (restrictTo b H.coeff) t =
      Fourier.target (table hs (b+b)) (restrictTo (b+b) H.coeff) t := by
  rw [Fourier.target,Fourier.target]
  change _ = ∑ j : Fin (b+b), H.coeff j * columns (labels hs t) j
  rw [Fin.sum_univ_eq_sum_range (fun j => H.coeff j * columns (labels hs t) j),sum_halves]
  apply sum_congr rfl
  intro j _
  rw [h _ (by omega),restrictTo,folded]
  ring

theorem folded_matches (hs : Roster m k s) (hH : H.natDegree < b+b)
    (h : Mirror (b+b) k H.coeff) (hw : Reflects (b+b) k w)
    (hd : (tablePoly (orderPoly m k) (listPoly s)).map toReal ∣
      wordPoly ℝ (b+b) w - H.map toReal) :
    LocalFourier.Matches (folded hs b) (restrictTo b H.coeff) (restrictTo b w) := by
  intro t
  rw [folded_target hs h,table_matches hs hH hd]
  simp only [table,restrictTo]
  rw [Fin.sum_univ_eq_sum_range (fun j => w j * (columns (labels hs t) j:ℝ)),sum_halves]
  apply sum_congr rfl
  intro j _
  rw [hw _ (by omega),folded,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  ring

end
end Arithmetic.Grid
