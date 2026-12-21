import Arithmetic.ShiftWeight

/-! Quantify the two errors in the moment of the truncated output. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre
noncomputable section

def W (n i : ℕ) (j : ℤ) := weight i (fold (((j:ℝ)+1)/n))
def truncate (u : Residues.Seq ℝ) (j : ℕ) := u j

variable {n i k T : ℕ} {z : ℂ} {v u : Residues.Seq ℝ}

theorem W_site {j : ℕ} (hj : j < n) (i : ℕ) : W n i j = weight i (point n (j+1)) := by
  have he : (((j:ℤ):ℝ)+1)/n = point n (j+1) := by simp [point]
  rw [W,he,fold_self (point_mem (by omega) hj)]

theorem W_bound (hi : i ≤ k) (n : ℕ) (j : ℤ) : |W n i j| ≤ bound k :=
  column_sup hi (fold_mem _)

theorem weight_zero (x : ℝ) : weight 0 x = 1 := by
  simp [weight,L,normFactor,raw]

theorem W_zero (n : ℕ) : W n 0 = fun _ => 1 := by
  funext j
  rw [W,weight_zero]

theorem W_change (hi : i ≤ k) (n : ℕ) : Change (W n i) (slopeBound k / n) := by
  intro j j'
  have hp : 0 ≤ slopeBound k := by unfold slopeBound; positivity
  refine (column_lip hi (fold _) (fold_mem _) (fold _) (fold_mem _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (fold_lip _ _) hp).trans_eq ?_
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n),div_mul_eq_mul_div,
    mul_div_assoc]

theorem pack_evaluation (u : ℕ → ℝ) (n i : ℕ) (z : ℂ) :
    Residues.evaluation Complex.ofRealHom (Residues.modulate (pack n u) (W n i)) z / n =
    observed n u z i := by
  rw [((pack_window n u).modulate _).evaluate,observed,normalized]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Residues.modulate_value,pack_site (mem_range.mp hj),W_site (mem_range.mp hj),
    Complex.ofReal_mul,Legendre.column,weight]
  ring

theorem Window.cost {B E : ℝ} (hu : Window (n+T) u) (hb : Sup u B)
    (hd : Difference v u (W n i) E) (hz : ‖z‖ = 1) :
    ‖observed n (truncate v) z i - Residues.evaluation Complex.ofRealHom u z/n‖ ≤
      (n*E+T*B)/n := by
  rw [observed,normalized,hu.evaluate,sum_range_add,← sub_div,norm_div,
    Complex.norm_natCast,sub_add_eq_sub_sub,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq
      (by rw [card_range,nsmul_eq_mul]))
    intro j hj
    rw [Legendre.column,truncate,← show W n i j = Polynomial.eval (point n (j+1)) (L i)
      from W_site (mem_range.mp hj) i,mul_comm (z^j),← mul_assoc,← sub_mul,norm_mul,norm_pow,
      hz,one_pow,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_sub_comm]
    exact hd j
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans_eq
      (by rw [card_range,nsmul_eq_mul]))
    intro j _
    rw [norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact hb _

def shiftCost (k T n : ℕ) := 2*(slopeBound k+bound k)*T/n

variable {J : ℕ} {ms : List ℕ} {R : Finset ℕ} {S : ℝ} {g : ℕ → ℕ → ℝ} {A : ℕ → ℝ}

theorem output_cost (hn : 0 < n) (hv : Window n v) (hu : Window n u)
    (hv' : Sup v 1) (hu' : Sup u 1) (hi : i ≤ k) (hz : ‖z‖ = 1)
    (J : ℕ) (hp : Residues.Positive ms) (pr : ∀ p ∈ R, 0 < p)
    (b : Residues.Budget R g A S) (hs : 0 < S) :
    ‖observed n (truncate (Residues.output J ms R g S v u)) z i -
      Residues.evaluation Complex.ofRealHom
        (Residues.output J ms R g S (Residues.modulate v (W n i)) (Residues.modulate u (W n i)))
        z/n‖ ≤ shiftCost k (ms.sum*J) n := by
  have hh : 0 ≤ slopeBound k / n := by unfold slopeBound; positivity
  have h := (hv.modulate (W n i)).output (hu.modulate (W n i)) J ms R g S
  refine (h.cost ((hv'.modulate (W_bound hi n)).output (hu'.modulate (W_bound hi n)) J hp pr b hs)
    (weighted_output hv' hu' (W_change hi n) hh J hp pr b hs) hz).trans_eq ?_
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [shiftCost,Nat.cast_mul]
  congr 1
  field_simp
  ring

end
end Arithmetic.ContinuousTime
