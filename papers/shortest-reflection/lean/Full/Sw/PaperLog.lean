import Sw.PlainCaps

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 62000
variable {d n i k r q G L p j : ℕ} {μ : ℕ → ℕ} {u c : Seq ℝ} {g : Seq ℤ}

theorem real_two : 693/1000 < Real.log 2 ∧ Real.log 2 < 6932/10000 := by
  let x : ℝ := 10001/10000
  have p : 0 < x := by unfold x; norm_num
  have y : x^6931 < 2 := by
    unfold x
    rw [div_pow,div_lt_iff₀ (by positivity)]
    exact_mod_cast (show (10001:ℕ)^6931 < 2*10000^6931 by decide +kernel)
  have z : 2 < x^6932 := by
    unfold x
    rw [div_pow,lt_div_iff₀ (by positivity)]
    exact_mod_cast (show 2*10000^6932 < (10001:ℕ)^6932 by decide +kernel)
  have lo : 1/10001 ≤ Real.log x := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h
    have e : x⁻¹ - 1 = -(1/10001) := by unfold x; norm_num
    linarith
  have hi : Real.log x ≤ 1/10000 :=
    (Real.log_le_sub_one_of_pos p).trans (by unfold x; norm_num)
  have a := Real.log_lt_log (by positivity) y
  have b := Real.log_lt_log (by norm_num) z
  rw [Real.log_pow] at a b
  push_cast at a b
  constructor <;> linarith

theorem exp_margin (l : 21000 ≤ (G:ℝ)*(693/1000)) (p : 0 < G) :
    ((2:ℝ)^G)⁻¹ < Real.exp (-21000) := by
  rw [←Real.exp_log (by positivity : 0 < ((2:ℝ)^G)⁻¹),Real.exp_lt_exp,Real.log_inv,
    Real.log_pow,neg_lt_neg_iff]
  exact l.trans_lt (mul_lt_mul_of_pos_left real_two.1 (by positivity))

theorem sup_margin : ((2:ℝ)^30400)⁻¹ < Real.exp (-21000) :=
  exp_margin (by norm_num) (by decide)

theorem power_slack (p : 2^61181 ≤ n) :
    32*((↑(2^88:ℕ)):ℝ)^3 * 2^82 ≤ (n:ℝ)*(((2:ℝ)^30400)⁻¹)^2 := by
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),←pow_mul]
  have z : 2^(5+88*3+82+30400*2) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 5+88*3+82+30400*2 ≤ 61181)) p
  rw [pow_add,pow_add,pow_add,pow_mul 2 88,show (2:ℕ)^5=32 from rfl] at z
  exact_mod_cast z

theorem inverse_tiny (a : L < 2^G) : (L:ℝ)*((2:ℝ)^G)⁻¹ < 1 := by
  rw [←div_eq_mul_inv,div_lt_one (by positivity)]
  exact_mod_cast a

end
end Shortest.Frequency
