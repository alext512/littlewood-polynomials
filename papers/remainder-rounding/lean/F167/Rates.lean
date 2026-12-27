import F167.Geometry

/-! The factor 18 follows from (1+1/j)^j ≤ exp(1) < 3. Each extra step is paid for by the length guard. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D s j l : ℕ}

/-- The bound for the difference order, including order zero. -/
def ratePow (n j : ℕ) := (6 * max (1:ℝ) j / n)^j

theorem rate_pos (hn : 0 < n) (j : ℕ) : 0 < ratePow n j := by
  unfold ratePow
  positivity

theorem growth_step (j : ℕ) :
    (max (1:ℝ) (j+1:ℕ)) ^ j ≤ (max (1:ℝ) j)^j * 3 := by
  let a := max (1:ℝ) j
  have hp : 0 < a := by unfold a; positivity
  have hh : max (1:ℝ) (j+1:ℕ) ≤ a * Real.exp (1/a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/a)) hp.le)
    rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne',Nat.cast_add,Nat.cast_one]
    have h : (j:ℝ) ≤ a := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have he : Real.exp (1/a)^j ≤ 3 := by
    rw [← Real.exp_nat_mul,mul_one_div]
    refine (Real.exp_le_exp.mpr ((div_le_one hp).mpr (le_max_right _ _))).trans ?_
    linarith [Real.exp_one_lt_d9]
  refine (pow_le_pow_left₀ (by positivity) hh j).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem rate_step (hn : 0 < n) (hj : j+1 ≤ D) :
    ratePow n (j+1) ≤ ratePow n j * (18 * D / (n:ℝ)) := by
  have hv : max (1:ℝ) (j+1:ℕ) ≤ D := by exact_mod_cast (max_le (by omega) hj)
  have he : (6 * max (1:ℝ) (j+1:ℕ) / n)^j ≤ ratePow n j * 3 := by
    rw [ratePow,div_pow,div_pow,mul_pow,mul_pow]
    have hh := mul_le_mul_of_nonneg_left (growth_step j) (show (0:ℝ) ≤ 6^j by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) (by positivity)
  rw [ratePow,pow_succ]
  calc _
      ≤ (ratePow n j * 3) * (6 * D / n) :=
        mul_le_mul he (by gcongr) (by positivity) (by have := rate_pos hn j; positivity)
    _ = _ := by ring

namespace Guard
variable (h : Guard m n D)
include h

theorem rate_absorb (hs : s ∈ Icc 1 D) (hj : j+1 ≤ D) :
    ratePow n (j+1) * s * (D:ℝ)^5 ≤ ratePow n j := by
  have hD : (s:ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hs).2
  have hN : 18 * (D:ℝ)^7 ≤ n := by exact_mod_cast h.long
  have hR := rate_pos h.np j
  calc _
      ≤ (ratePow n j * (18*D/(n:ℝ))) * D * (D:ℝ)^5 := by
        gcongr
        exact rate_step h.np hj
    _ = ratePow n j * (18 * (D:ℝ)^7 / n) := by ring
    _ ≤ _ := mul_le_of_le_one_right hR.le ((div_le_one h.nr).mpr hN)

theorem rate_log (hs : s ∈ Icc 1 D) (hl : l ≤ j) (hj : j ≤ D) :
    Real.log (ratePow n j) + j * (Real.log s + 5*Real.log D) ≤
      Real.log (ratePow n l) + l * (Real.log s + 5*Real.log D) := by
  induction j, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have he := h.rate_absorb hs hj
    have hp : 0 < s := (mem_Icc.mp hs).1
    have hd := h.dp
    have hv := rate_pos h.np (j+1)
    have hw := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Nat.cast_ofNat] at hw
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hw,ih (Nat.le_of_succ_le hj)]

end Guard

end
end F167
