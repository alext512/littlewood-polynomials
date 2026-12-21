import Arithmetic.LegendreDerivative
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Orthogonality by integration of a polynomial derivative. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

def area (F : ℝ[X]) : ℝ := ∫ x in (0:ℝ)..1, eval x F

theorem area_derivative (F : ℝ[X]) :
    area (derivative F) = eval 1 F - eval 0 F :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => F.hasDerivAt x)
    ((derivative F).continuous.intervalIntegrable _ _)

theorem area_sub (F G : ℝ[X]) : area (F-G) = area F - area G := by
  simp only [area,eval_sub]
  exact intervalIntegral.integral_sub (F.continuous.intervalIntegrable _ _)
    (G.continuous.intervalIntegrable _ _)

theorem area_scale (c : ℝ) (F : ℝ[X]) : area (C c * F) = c * area F := by
  simp only [area,eval_mul,eval_C,intervalIntegral.integral_const_mul]

def wronskian (n m : ℕ) :=
  weight * derivative (raw n) * raw m - weight * derivative (raw m) * raw n

theorem wronskian_eq (n m : ℕ) :
    derivative (wronskian n m) =
      C ((m:ℝ)*(m+1)-(n:ℝ)*(n+1)) * (raw n * raw m) := by
  rw [wronskian,derivative_sub,derivative_mul,derivative_mul (g := raw n),
    equation,equation]
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,map_natCast,_root_.map_one]
  ring

theorem raw_orthogonal {n m : ℕ} (h : n ≠ m) : area (raw n * raw m) = 0 := by
  have he : area (derivative (wronskian n m)) = 0 := by
    rw [area_derivative]
    simp [wronskian,weight]
  have hn : (m:ℝ)*(m+1)-(n:ℝ)*(n+1) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show m*(m+1) ≠ n*(n+1) by
      rcases lt_or_gt_of_ne h with h|h <;> nlinarith)
  rw [wronskian_eq,area_scale] at he
  exact (mul_eq_zero.mp he).resolve_left hn

end
end Arithmetic.Legendre
