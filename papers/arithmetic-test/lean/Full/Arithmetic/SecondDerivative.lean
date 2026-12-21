import Arithmetic.LegendreDerivative

/-! A direct second derivative estimate from the adjacent recurrence. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

theorem derivative_two (n : ℕ) :
    derivative (derivative (raw (n+1))) =
      coord * derivative (derivative (raw n)) +
      2*((n:ℝ[X])+2)*derivative (raw n) := by
  rw [(coupled n).1,derivative_add,derivative_mul,derivative_coord,
    derivative_mul (f := 2*((n:ℝ[X])+1)),derivative_mul (f := 2)]
  simp only [derivative_add,derivative_natCast,derivative_one,derivative_ofNat]
  ring

theorem second_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (derivative (derivative (raw n)))| ≤ ((n:ℝ)*(n+1))^2 := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    have hc : |eval x coord| ≤ 1 := raw_bound 1 hx
    rw [derivative_two,eval_add,eval_mul,eval_mul,eval_mul,eval_add,eval_ofNat,eval_natCast,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((n:ℝ)+2))]
    have h1 := mul_le_mul hc ih (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left (derivative_bound n hx)
      (by positivity : (0:ℝ) ≤ 2*((n:ℝ)+2))
    linarith only [h1,h2,pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
      pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 2, Nat.cast_nonneg (α := ℝ) n]

theorem L_second_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (derivative (derivative (L n)))| ≤ normFactor n * ((n:ℝ)*(n+1))^2 := by
  rw [L,derivative_C_mul,derivative_C_mul,eval_mul,eval_C,abs_mul,abs_of_pos (normFactor_pos _)]
  exact mul_le_mul_of_nonneg_left (second_bound n hx) (normFactor_pos _).le

end
end Arithmetic.Legendre
