import Arithmetic.LegendreBound

/-! Differential identities on [0,1] and the associated self-adjoint
differential equation. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

theorem derivative_coord : derivative coord = 2 := by
  rw [coord,derivative_sub,derivative_C_mul,derivative_X,derivative_one,mul_one,sub_zero,
    _root_.map_ofNat]

theorem coupled (n : ℕ) :
    derivative (raw (n+1)) = coord * derivative (raw n) + 2*((n:ℝ[X])+1) * raw n ∧
    coord * derivative (raw (n+1)) = derivative (raw n) + 2*((n:ℝ[X])+1) * raw (n+1) := by
  induction n with
  | zero => simp [raw,derivative_coord,mul_comm]
  | succ n ih =>
    obtain ⟨hl,hr⟩ := ih
    have hu := recurrence n
    have hd := congrArg derivative hu
    rw [derivative_C_mul,derivative_sub,derivative_C_mul,derivative_C_mul,
      derivative_mul,derivative_coord] at hd
    have hn : (n:ℝ[X])+2 ≠ 0 := by
      have hh := C_ne_zero.mpr (by positivity : (n:ℝ)+2 ≠ 0)
      simpa only [_root_.map_add,map_natCast,_root_.map_ofNat] using hh
    simp only [_root_.map_add,_root_.map_mul,map_natCast,_root_.map_ofNat,
      _root_.map_one] at hd hu
    simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one]
    have h1 : derivative (raw (n+2)) =
        coord * derivative (raw (n+1)) + 2*((n:ℝ[X])+1+1) * raw (n+1) := by
      apply mul_left_cancel₀ hn
      linear_combination hd + ((n:ℝ[X])+1) * hr
    refine ⟨h1,?_⟩
    linear_combination coord * h1 + coord * hr - hl - 2*hu

def weight : ℝ[X] := X * (1-X)

theorem weighted (n : ℕ) :
    2 * weight * derivative (raw (n+1)) =
      ((n:ℝ[X])+1) * (raw n - coord * raw (n+1)) := by
  obtain ⟨hl,hr⟩ := coupled n
  have hw : 4 * weight = 1 - coord^2 := by
    rw [weight,coord,_root_.map_ofNat]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ[X]) ≠ 0)
  linear_combination derivative (raw (n+1)) * hw + hl - coord * hr

theorem equation (n : ℕ) :
    derivative (weight * derivative (raw n)) =
      -((n:ℝ[X])*(n+1)) * raw n := by
  cases n with
  | zero => simp [raw]
  | succ n =>
    have he := congrArg derivative (weighted n)
    rw [mul_assoc,← _root_.map_ofNat C 2,derivative_C_mul,
      derivative_mul (f := (n:ℝ[X])+1),derivative_add,derivative_natCast,derivative_one,derivative_sub,
      derivative_mul (f := coord),derivative_coord,_root_.map_ofNat] at he
    simp only [Nat.cast_succ]
    apply mul_left_cancel₀ (by norm_num : (2:ℝ[X]) ≠ 0)
    linear_combination he - ((n:ℝ[X])+1)*(coupled n).2

theorem derivative_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (derivative (raw n))| ≤ (n:ℝ)*(n+1) := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    have hc : |eval x coord| ≤ 1 := raw_bound 1 hx
    rw [(coupled n).1,eval_add,eval_mul,eval_mul,eval_mul,eval_add,eval_ofNat,eval_natCast,
      eval_one,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((n:ℝ)+1))]
    have h1 := mul_le_mul hc ih (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left (raw_bound n hx)
      (by positivity : (0:ℝ) ≤ 2*((n:ℝ)+1))
    linarith only [h1,h2]

theorem L_derivative_bound (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |eval x (derivative (L n))| ≤ normFactor n * ((n:ℝ)*(n+1)) := by
  rw [L,derivative_C_mul,eval_mul,eval_C,abs_mul,abs_of_pos (normFactor_pos _)]
  exact mul_le_mul_of_nonneg_left (derivative_bound n hx) (normFactor_pos _).le

end
end Arithmetic.Legendre
