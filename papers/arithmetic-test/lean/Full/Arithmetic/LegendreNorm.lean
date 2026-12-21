import Arithmetic.LegendreOrthogonal

/-! Exact normalization by telescoping adjacent square integrals. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

def bridge (n : ℕ) :=
  2 * raw n * raw (n+1) - coord * (raw n * raw n + raw (n+1) * raw (n+1))

theorem bridge_derivative (n : ℕ) :
    derivative (bridge n) =
      C (4*(n:ℝ)+2) * (raw n * raw n) - C (4*(n:ℝ)+6) * (raw (n+1) * raw (n+1)) := by
  simp only [bridge,derivative_sub,derivative_add,derivative_mul,derivative_ofNat,
    derivative_coord,_root_.map_add,_root_.map_mul,map_natCast,_root_.map_ofNat]
  linear_combination 2 * raw n * (coupled n).1 - 2 * raw (n+1) * (coupled n).2

theorem bridge_area (n : ℕ) : area (derivative (bridge n)) = 0 := by
  rw [area_derivative]
  simp only [bridge,coord,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat,
    raw_one,raw_zero,pow_succ]
  ring

theorem raw_norm (n : ℕ) : (2*(n:ℝ)+1) * area (raw n * raw n) = 1 := by
  induction n with
  | zero => simp [raw,area,intervalIntegral.integral_const]
  | succ n ih =>
    have h := bridge_area n
    rw [bridge_derivative,area_sub,area_scale,area_scale] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

theorem normFactor_sq (n : ℕ) : normFactor n ^ 2 = 2*(n:ℝ)+1 := by
  rw [normFactor,Real.sq_sqrt (by positivity)]

theorem L_orthonormal (i j : ℕ) : area (L i * L j) = if i = j then 1 else 0 := by
  rw [L,L,mul_mul_mul_comm,← map_mul,area_scale]
  split_ifs with h
  · subst j
    rw [← sq,normFactor_sq,raw_norm]
  · rw [raw_orthogonal h,mul_zero]

theorem orthonormal (i j : ℕ) :
    (∫ x in (0:ℝ)..1, eval x (L i) * eval x (L j)) = if i = j then 1 else 0 := by
  simpa only [area,eval_mul] using L_orthonormal i j

end
end Arithmetic.Legendre
