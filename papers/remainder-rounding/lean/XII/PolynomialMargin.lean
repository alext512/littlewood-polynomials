import XII.Dominates

/-! Part B §1 with a literal quantifier over every real polynomial in the order and log length. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q : ℕ} {S x y γ : ℝ}

/-- The outer variable is the log length. The inner variable is the order. -/
def evalTwo (R : ℝ[X][X]) (x y : ℝ) := eval x (eval (C y) R)

theorem unary_budget (R : ℝ[X]) (hs : 1 ≤ S) (hx : |x| ≤ S) :
    |eval x R| ≤ (∑ i ∈ range (R.natDegree+1), |R.coeff i|)*S^R.natDegree := by
  rw [eval_eq_sum_range,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg _) hx i).trans
    (pow_le_pow_right₀ hs (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem polynomial_budget (R : ℝ[X][X]) :
    ∃ (a : ℝ) (e : ℕ), 0 ≤ a ∧ ∀ S x y : ℝ, 1 ≤ S → |x| ≤ S → |y| ≤ S →
      |evalTwo R x y| ≤ a*S^e := by
  induction R using Polynomial.induction_on' with
  | add G H hg hh =>
    obtain ⟨a,d,ha,hu⟩ := hg
    obtain ⟨b,e,hb,hv⟩ := hh
    refine ⟨a+b,max d e,add_nonneg ha hb,fun s x y hs hx hy => ?_⟩
    rw [evalTwo,eval_add,eval_add,add_mul]
    apply le_trans (abs_add_le _ _)
    exact add_le_add ((hu s x y hs hx hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (le_max_left _ _)) ha))
      ((hv s x y hs hx hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (le_max_right _ _)) hb))
  | monomial j G =>
    let a := ∑ i ∈ range (G.natDegree+1), |G.coeff i|
    refine ⟨a,G.natDegree+j,sum_nonneg (fun _ _ => abs_nonneg _),fun s x y hs hx hy => ?_⟩
    have hu := unary_budget G hs hx
    rw [evalTwo,eval_monomial,eval_mul,eval_pow,eval_C,abs_mul,abs_pow,pow_add,← mul_assoc]
    exact mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hy j) (by positivity)
      ((abs_nonneg _).trans hu)

theorem Family.every_polynomial (h : Family P Q) (hg : 0 < γ) (R : ℝ[X][X]) :
    ∀ᶠ r : ℕ in atTop,
      |evalTwo R (demand Q r) (Real.log (sites P Q r))| / sites P Q r <
        tolerance (sites P Q r) r γ := by
  obtain ⟨a,e,_,hb⟩ := polynomial_budget R
  filter_upwards [h.beats hg a e] with r hr
  apply lt_of_le_of_lt _ hr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hb _ _ _ (scale_one _ _)
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    linarith only [scale_k (sites P Q r) (demand Q r),Nat.cast_nonneg (α:=ℝ) (demand Q r)]
  rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact scale_h _ _

end
end XII
