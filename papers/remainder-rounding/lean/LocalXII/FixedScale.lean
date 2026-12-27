import LocalXII.FixedTwo

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

theorem scale_on_progressions (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ along a b j / rho a b →
      k < T (a*b^j) ∧ logB (a*b^j) k = k * rho a b := by
  have pos := (rho_bounds a hb).1
  filter_upwards [dyadic_small ha hb even pos,common_small a b pos] with j hd hp k hk fit
  obtain ⟨le,two⟩ := hd k fit
  refine ⟨le,le_antisymm ?_ (fixed_lower ha hb hk j)⟩
  rcases (maxB (a*b^j) hk).1 with e|⟨d,q,odd,no,e⟩
  · rw [e,logTwoRate,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left two.le (by positivity)
  rw [e,score_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases lock : d.minFac ∣ b
  · exact (hp d q lock no).le
  · exact fixed_odd ha hb q odd no lock

theorem fixed_margin {c : ℝ} (pos : 0 < c)
    (pn : 0 < n) (hk : 0 < k) (large : 2/c ≤ Real.log n)
    (scale : logB n k = k*c)
    (margin : (k:ℝ) ≤ Real.log n / c - (9432/c) * Real.log (Real.log n))
    (above : 1 ≤ Real.log n) : (2*k:ℝ)^4716 * B n k ≤ n := by
  have ll := Real.log_nonneg above
  have size := margin.trans (sub_le_self _ (mul_nonneg (by positivity) ll))
  have p := Real.log_natCast_nonneg n
  have lim : (2:ℝ)*k ≤ (Real.log n)^2 := by
    calc
      _ ≤ 2*(Real.log n / c) := by gcongr
      _ = 2/c*Real.log n := by ring
      _ ≤ _ := by rw [sq]; gcongr
  have pay := Real.log_le_log (by positivity) lim
  rw [Real.log_pow] at pay
  have pay' := mul_le_mul_of_nonneg_right margin pos.le
  rw [sub_mul,div_mul_cancel₀ _ pos.ne',mul_right_comm _ _ c,
    div_mul_cancel₀ _ pos.ne'] at pay'
  have pb : 0 < B n k := (B_one n hk).trans' zero_lt_one
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) pb.ne',Real.log_pow,B,Real.log_exp,scale]
  push_cast at pay ⊢
  linarith only [pay,pay']

end Spec

end
end LocalXII
