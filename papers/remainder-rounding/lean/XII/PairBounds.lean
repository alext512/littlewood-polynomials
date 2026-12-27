import XII.PairFormula

/-! An explicit bound on the only two visible power moments. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {r i : ℕ} {z : ℂ} {F : ℂ[X]} {A : ℝ}

def pairMass (r : ℕ) := ((r+1).factorial:ℝ) * ((r:ℝ)+2)

theorem moment_lower (hz : ‖z‖ = 1) (hd : (X-C z)^r ∣ F)
    (hj : ‖eval z (hasseDeriv r F)‖ ≤ A) : ‖pair F z r‖ ≤ pairMass r * A := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  rw [(pair_formulas hn hd).1,norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one,Complex.norm_natCast]
  have hh : (r.factorial:ℝ) ≤ (r+1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ r)
  apply mul_le_mul _ hj (norm_nonneg _) (by unfold pairMass; positivity)
  exact hh.trans (le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))

theorem moment_next (hz : ‖z‖ = 1) (hd : (X-C z)^r ∣ F)
    (hj : ‖eval z (hasseDeriv r F)‖ ≤ A) (hh : ‖eval z (hasseDeriv (r+1) F)‖ ≤ A) :
    ‖pair F z (r+1)‖ ≤ pairMass r * A := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have ha := (norm_nonneg _).trans hj
  rw [(pair_formulas hn hd).2,norm_mul,norm_mul,norm_pow,hz,one_pow,mul_one,
    Complex.norm_natCast,pairMass,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,hz,one_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat]
  linarith only [ha,hh,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α:=ℝ) r),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) ha]

theorem pair_bounds (hz : ‖z‖ = 1) (hd : (X-C z)^r ∣ F)
    (hj : ‖eval z (hasseDeriv r F)‖ ≤ A) (hh : ‖eval z (hasseDeriv (r+1) F)‖ ≤ A)
    (hi : r ≤ i) (hu : i ≤ r+1) : ‖pair F z i‖ ≤ pairMass r * A := by
  rcases Nat.eq_or_lt_of_le hi with rfl|he
  · exact moment_lower hz hd hj
  rw [show i = r+1 by omega]
  exact moment_next hz hd hj hh

theorem pair_lower_zero (hz : ‖z‖ = 1) (hd : (X-C z)^r ∣ F) (hi : i < r) :
    pair F z i = 0 :=
  (pair_dvd (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)) r F).mp hd i hi

end
end XII.Frame
