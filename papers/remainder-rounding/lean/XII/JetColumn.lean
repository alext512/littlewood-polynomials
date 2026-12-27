import XII.PairBounds
import XII.FrameCoeff
import XII.Criterion

/-! The actual normalized columns with the loss n to the power r+1 in the denominator. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {n r i j Q : ℕ} {z : ℂ} {F : ℂ[X]} {H : ℤ[X]} {A : ℝ}

def legMass (r : ℕ) := (2*(r:ℝ)+3)*8^(r+1)

def jetMass (r : ℕ) := ((r:ℝ)+2)*(legMass r * pairMass r)

theorem column_term (hn : 0 < n) (hz : ‖z‖ = 1) (hd : (X-C z)^r ∣ F)
    (hj : ‖eval z (hasseDeriv r F)‖ ≤ A) (hh : ‖eval z (hasseDeriv (r+1) F)‖ ≤ A)
    (hu : j ≤ r+1) (hi : i ≤ j) :
    ‖((L j).coeff i:ℂ)*pair F z i/(n:ℂ)^i‖ ≤ legMass r*(pairMass r*A)/(n:ℝ)^r := by
  have ha := (norm_nonneg _).trans hj
  have hb : 0 ≤ legMass r := by unfold legMass; positivity
  have hc : 0 ≤ pairMass r := by unfold pairMass; positivity
  rcases lt_or_ge i r with he|he
  · rw [pair_lower_zero hz hd he,mul_zero,zero_div,norm_zero]
    positivity
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div₀ (by positivity) (mul_le_mul (uniform_coeff hu i)
    (pair_bounds hz hd hj hh he (hi.trans hu)) (norm_nonneg _) hb)
    (by positivity) (pow_le_pow_right₀ h1 he)

theorem jet_column (hn : 0 < n) (hz : ‖z‖ = 1) (hF : F.natDegree < n)
    (hd : (X-C z)^r ∣ F) (hj : ‖eval z (hasseDeriv r F)‖ ≤ A)
    (hh : ‖eval z (hasseDeriv (r+1) F)‖ ≤ A) (hu : j ≤ r+1) :
    ‖colSum n j F.coeff z‖ ≤ jetMass r*A/(n:ℝ)^(r+1) := by
  have ha := (norm_nonneg _).trans hj
  have hb : 0 ≤ legMass r := by unfold legMass; positivity
  have hc : 0 ≤ pairMass r := by unfold pairMass; positivity
  rw [col_expand,F167.on_sites hF,norm_div,Complex.norm_natCast,pow_succ,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i hi =>
    column_term hn hz hd hj hh hu (Nat.le_of_lt_succ (mem_range.mp hi)))).trans ?_)
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]
  have he : (j:ℝ)+1 ≤ (r:ℝ)+2 := by
    have hh : (j:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hu
    linarith only [hh]
  exact (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ legMass r*(pairMass r*A)/(n:ℝ)^r)).trans_eq (by unfold jetMass; ring)

theorem mapped_dvd (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) (hd : cyclotomic Q ℤ^r ∣ H) :
    (X-C z)^r ∣ H.map toC := by
  rw [taylor_dvd_iff]
  intro i hi
  rw [hasse_map,eval_toC]
  exact jet_zero hq hz hd hi

theorem jet_coord (hH : H.natDegree < n) (hq : 0 < Q) (hz : IsPrimitiveRoot z Q)
    (hd : cyclotomic Q ℤ^r ∣ H) (hj : ‖aeval z (hasseDeriv r H)‖ ≤ A)
    (hh : ‖aeval z (hasseDeriv (r+1) H)‖ ≤ A) (hu : j ≤ r+1) :
    ‖colSum n j (H.map toC).coeff z‖ ≤ jetMass r*A/(n:ℝ)^(r+1) := by
  refine jet_column ((Nat.zero_le _).trans_lt hH) (primitive_norm hq hz)
    (natDegree_map_le.trans_lt hH) (mapped_dvd hq hz hd) ?_ ?_ hu
  · rwa [hasse_map,eval_toC]
  rwa [hasse_map,eval_toC]

theorem zero_coord (hH : H.natDegree < n) (hq : 0 < Q) (hz : IsPrimitiveRoot z Q)
    (hd : cyclotomic Q ℤ^r ∣ H) (hj : j < r) :
    colSum n j (H.map toC).coeff z = 0 := by
  apply col_zero
  intro i hi
  rw [F167.on_sites (natDegree_map_le.trans_lt hH)]
  exact pair_lower_zero (primitive_norm hq hz) (mapped_dvd hq hz hd) (hi.trans_lt hj)

theorem value_coord (hH : H.natDegree < n) (z : ℂ) :
    colSum n 0 (H.map toC).coeff z = aeval z H / (n:ℂ) := by
  rw [col_leading (fun _ hi => (Nat.not_lt_zero _ hi).elim),F167.on_sites
    (natDegree_map_le.trans_lt hH),pair_zero,eval_toC]
  simp [L,normFactor,raw]

end
end XII.Frame
