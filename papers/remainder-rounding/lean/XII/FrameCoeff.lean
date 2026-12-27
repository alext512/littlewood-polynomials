import XII.Quad

/-! Exponential coefficient norm of the normalized shifted Legendre polynomials from their recurrence. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {i j r : ℕ}

theorem coord_bound (G : ℝ[X]) (A : ℝ) (ha : 0 ≤ A) (hc : ∀ i, |G.coeff i| ≤ A) (i : ℕ) :
    |(Arithmetic.Legendre.coord*G).coeff i| ≤ 3*A := by
  have he : |(X*G).coeff i| ≤ A := by
    cases i with
    | zero => simpa using ha
    | succ i => rw [coeff_X_mul]; exact hc i
  rw [Arithmetic.Legendre.coord,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hc i,he]

theorem raw_bound (j : ℕ) : ∀ i, |(raw j).coeff i| ≤ (8:ℝ)^j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    intro i
    rw [raw,coeff_one]
    split <;> norm_num
  | one =>
    intro i
    have hc (i : ℕ) : |(1:ℝ[X]).coeff i| ≤ 1 := by rw [coeff_one]; split <;> norm_num
    have he := coord_bound _ _ zero_le_one hc i
    rw [mul_one] at he
    rw [raw,pow_one]
    linarith only [he]
  | more j hj hs =>
    intro i
    have he := congrArg (fun G : ℝ[X] => G.coeff i) (recurrence j)
    dsimp only at he
    rw [coeff_C_mul,coeff_sub,coeff_C_mul,coeff_C_mul] at he
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+2)
    rw [← abs_of_pos (by positivity : 0 < (j:ℝ)+2),← abs_mul,he]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*(j:ℝ)+3),
      abs_of_pos (by positivity : 0 < (j:ℝ)+1),abs_of_pos (by positivity : 0 < (j:ℝ)+2)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (coord_bound _ _ (by positivity : 0 ≤ (8:ℝ)^(j+1)) hs i) (by positivity))
      (mul_le_mul_of_nonneg_left (hj i) (by positivity)))
    rw [pow_succ,pow_add]
    linarith only [show (0:ℝ) ≤ 8^j by positivity,show (0:ℝ) ≤ (j:ℝ)*8^j by positivity]

theorem coeff_bound (j i : ℕ) :
    |(L j).coeff i| ≤ (2*(j:ℝ)+1)*8^j := by
  rw [L,coeff_C_mul,abs_mul,abs_of_pos (normFactor_pos j)]
  exact mul_le_mul (normFactor_le j) (raw_bound j i) (abs_nonneg _) (by positivity)

theorem coeff_sum (j : ℕ) :
    ∑ i ∈ range (j+1), |(L j).coeff i| ≤ (j+1:ℝ)*((2*(j:ℝ)+1)*8^j) := by
  refine (sum_le_card_nsmul _ _ _ (fun i _ => coeff_bound j i)).trans_eq ?_
  rw [card_range,nsmul_eq_mul,Nat.cast_succ]

theorem uniform_coeff (hj : j ≤ r+1) (i : ℕ) :
    ‖((L j).coeff i:ℂ)‖ ≤ (2*(r:ℝ)+3)*8^(r+1) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have hh : (j:ℝ) ≤ r+1 := by exact_mod_cast hj
  exact (coeff_bound j i).trans (mul_le_mul (by linarith)
    (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity))

end
end XII.Frame
