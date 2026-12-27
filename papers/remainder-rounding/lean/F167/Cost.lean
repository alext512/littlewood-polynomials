import F167.Geometry

/-! The exact quantitative loss pays for both excluded reflections and the requested exponent. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n b D : ℕ}

namespace Guard
variable (h : Guard m n D)
include h

theorem cost :
    Real.log 4 + rankB m * Real.log (mesh (rankB m) n) + Real.log 2 ≤
      n * delta m n D / 8 := by
  have he : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  linarith only [h.E_one,h.allowance,entropy (m:=m) (n:=n),he,Real.log_two_lt_d9]

theorem mass_cost :
    2 * Real.exp (-delta m n D / 2 * (n/2:ℕ)) ≤
      Real.exp (-(Real.log 4 + rankB m * Real.log (mesh (rankB m) n))) := by
  have hn : (n:ℝ) ≤ 4 * (↑(n/2:ℕ):ℝ) := by
    have := h.dp
    have := h.spread
    exact_mod_cast (show n ≤ 4 * (n/2) by omega)
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_add,Real.exp_le_exp,
    Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hn h.delta_pos.le,h.cost]

theorem count_cost :
    Real.log 4 + rankB m * Real.log (mesh (rankB m) n) + n * delta m n D / 8 ≤
      delta m n D * n / 2 := by
  linarith only [h.cost,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    mul_nonneg h.delta_pos.le h.nr.le]

end Guard

theorem Guard.fold_cost (h : Guard m (b+b) D) :
    Real.log 4 + rankB m * Real.log (mesh (rankB m) (b+b)) +
      ↑(b+b:ℕ) * delta m (b+b) D / 8 ≤ delta m (b+b) D * b / 2 := by
  have he := h.cost
  rw [Nat.cast_add] at he ⊢
  linarith only [he,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end
end F167
