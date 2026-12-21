import Arithmetic.PhaseSums

/-! Hermitian products on either finite grid in (32), for any pair
of unit roots and all allowed polynomial degrees. -/
namespace Arithmetic.Legendre
open Polynomial Finset
open scoped ComplexConjugate Classical
noncomputable section

def column (b o : ℕ) (z : ℂ) (i t : ℕ) :=
  z^t * ((eval (point b (t+o)) (L i):ℝ):ℂ)

def entry (b o : ℕ) (z w : ℂ) (i j : ℕ) :=
  (∑ t ∈ range b, column b o z i t * conj (column b o w j t)) / b

def gramCost (D : ℕ) := 3 * (D:ℝ)^2 * quadBound D

variable {b o d e i j D : ℕ} {z w : ℂ}

theorem entry_sum (b o : ℕ) (z w : ℂ) (i j : ℕ) :
    entry b o z w i j = phaseSum b o (z*conj w) (factor i j) / b := by
  rw [entry,phaseSum]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [column,column,_root_.map_mul,_root_.map_pow,Complex.conj_ofReal,
    mul_pow,factor,Complex.ofReal_mul]
  ring

theorem entry_equal (hi : i ≤ D) (hj : j ≤ D) (hb : 0 < b) (ho : o ≤ 1) (hz : ‖z‖ = 1) :
    ‖entry b o z z i j - (if i = j then 1 else 0)‖ ≤ quadBound D / b := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have hh : entry b o z z i j =
      ((∑ t ∈ range b, factor i j (point b (t+o))) / b:ℝ) := by
    rw [entry_sum,he,phaseSum]
    simp
  rw [hh]
  have hx : (if i = j then 1 else 0 : ℂ) = ((if i = j then 1 else 0 : ℝ):ℂ) := by
    split <;> simp
  rw [hx,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact diagonal_grid hi hj hb ho

theorem entry_different (hi : i ≤ D) (hj : j ≤ D) (hb : 0 < b) (ho : o ≤ 1)
    (hd : 0 < d) (he : 0 < e) (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e)
    (hne : z ≠ w) :
    ‖entry b o z w i j‖ ≤ 3 * (↑(d*e:ℕ):ℝ) * quadBound D / b := by
  rw [entry_sum,← Complex.inv_eq_conj (primitive_norm he hw),← div_eq_mul_inv]
  apply off_diagonal_grid hi hj hb ho (Nat.mul_pos hd he)
  · rw [div_pow,(hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right _ _),
      (hw.pow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _),one_div,inv_one]
  · rw [norm_div,primitive_norm hd hz,primitive_norm he hw,div_one]
  · exact mt (div_eq_one_iff_eq (hw.ne_zero he.ne')).mp hne

theorem entry_estimate (hi : i ≤ D) (hj : j ≤ D) (hb : 0 < b) (ho : o ≤ 1)
    (hd : 0 < d) (he : 0 < e) (hd' : d ≤ D) (he' : e ≤ D)
    (hz : IsPrimitiveRoot z d) (hw : IsPrimitiveRoot w e) :
    ‖entry b o z w i j - (if z = w ∧ i = j then 1 else 0)‖ ≤ gramCost D / b := by
  have hs : 0 ≤ quadBound D := by unfold quadBound; positivity
  have hp : (1:ℝ) ≤ D := by exact_mod_cast hd.trans_le hd'
  by_cases hn : z = w
  · subst w
    simp only [true_and]
    refine (entry_equal hi hj hb ho (primitive_norm hd hz)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_left hs (by nlinarith)
  · rw [if_neg (fun h => hn h.1),sub_zero]
    refine (entry_different hi hj hb ho hd he hz hw hn).trans ?_
    unfold gramCost
    have hh : (↑(d*e:ℕ):ℝ) ≤ (D:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul hd' he'
    gcongr

end
end Arithmetic.Legendre
