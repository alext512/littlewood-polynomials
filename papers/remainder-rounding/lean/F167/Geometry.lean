import F167.Budget

/-! The length guard supplies the required sampling and finite difference strides. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D j : ℕ}

/-- The convention at zero keeps the logarithm defined for a constant mode. -/
def stride (n j : ℕ) := n / (2 * max 1 j)

theorem stride_upper (n j : ℕ) : 2*(j*stride n j) ≤ n := by
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (le_max_right 1 j))).trans
    (Nat.mul_div_le _ _)

namespace Guard
variable (h : Guard m n D)
include h

theorem many (hj : j ≤ 7) : 18*D^j ≤ n :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.dp hj)).trans h.long

theorem spread : 18*D ≤ n := by simpa using h.many (j:=1) (by decide)

theorem grid : D + D*(D+1) ≤ n := by
  have hh := h.many (j:=2) (by decide)
  have := h.dp
  nlinarith

theorem stride_lower (hj : j ≤ D) : n ≤ 3 * max 1 j * stride n j := by
  have ht := Nat.lt_mul_div_succ n (by have := h.dp; positivity : 0 < 2 * max 1 j)
  have he : 6*max 1 j ≤ n := by have := h.spread; have := h.dp; omega
  unfold stride
  nlinarith

theorem stride_pos (hj : j ≤ D) : 0 < stride n j := by
  have hh := h.stride_lower hj
  have := h.np
  exact Nat.pos_of_ne_zero (fun hz => by rw [hz,mul_zero] at hh; omega)

theorem stride_room (j : ℕ) : D^4 + j*stride n j < n := by
  have hh := h.many (j:=4) (by decide)
  have hp := h.np
  have hv := stride_upper n j
  omega

theorem rate (hj : j ≤ D) :
    2 / (stride n j:ℝ) ≤ 6 * max (1:ℝ) j / n := by
  have hs : (0:ℝ) < stride n j := by exact_mod_cast h.stride_pos hj
  rw [div_le_div_iff₀ hs h.nr]
  have hw : (n:ℝ) ≤ 3 * max (1:ℝ) j * stride n j := by exact_mod_cast h.stride_lower hj
  linarith

end Guard

end
end F167
