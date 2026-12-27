import XII.Measure
import Mathlib.Data.Nat.Choose.Cast
import XII.Derivative

/-! Exact triangular conversion for the two changed degrees at every nonzero root. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {r : ℕ} {z : ℂ} {F : ℂ[X]}

theorem first_pair (z : ℂ) (F : ℂ[X]) : pair F z 1 = z * eval z (derivative F) := by
  have hd : (X-C z) ∣ F-C (eval z F) := dvd_iff_isRoot.mpr (by simp [IsRoot.def])
  obtain ⟨G,hG⟩ := hd
  have hh : F = (X-C z)*G + C (eval z F) := sub_eq_iff_eq_add.mp hG
  have he (H : ℂ[X]) (a : ℂ) : pair (H+C a) z 1 = pair H z 1 := by
    rw [pair,drive_add,Pi.add_apply,drive_C]
    simp [pair,Arithmetic.oscillation]
  rw [hh,he,pair_step,Finset.sum_range_one,pair_zero,_root_.map_add,derivative_mul,
    derivative_X_sub_C,derivative_C]
  simp

theorem leading_pair (hz : z ≠ 0) (F : ℂ[X]) (r : ℕ) :
    pair ((X-C z)^r * F) z r = (r.factorial:ℂ) * z^r * eval z F := by
  induction r with
  | zero => simp [pair_zero]
  | succ r ih =>
    have hh := (pair_dvd hz r _).mp (dvd_mul_right ((X-C z)^r) F)
    rw [pow_succ',mul_assoc,pair_step,Finset.sum_range_succ,sum_eq_zero]
    · rw [zero_add,Nat.choose_succ_self_right,ih,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      ring
    intro i hi
    rw [hh _ (mem_range.mp hi),mul_zero]

theorem next_pair (hz : z ≠ 0) (F : ℂ[X]) (r : ℕ) :
    pair ((X-C z)^r * F) z (r+1) =
      ((r+1).factorial:ℂ) * z^r * (z*eval z (derivative F) + (r:ℂ)/2 * eval z F) := by
  induction r with
  | zero => simp [first_pair]
  | succ r ih =>
    have hh := (pair_dvd hz r _).mp (dvd_mul_right ((X-C z)^r) F)
    have hc : (r+1+1).choose r = (r+1+1).choose 2 := by
      simpa only [show r+1+1-2 = r by omega] using Nat.choose_symm (show 2 ≤ r+1+1 by omega)
    rw [pow_succ',mul_assoc,pair_step,Finset.sum_range_succ,Finset.sum_range_succ,sum_eq_zero]
    · rw [zero_add,leading_pair hz,ih,Nat.choose_succ_self_right,hc,Nat.cast_choose_two,
        Nat.factorial_succ (r+1),Nat.factorial_succ r,pow_succ]
      push_cast
      ring
    intro i hi
    rw [hh _ (mem_range.mp hi),mul_zero]

theorem pair_formulas (hz : z ≠ 0) (hd : (X-C z)^r ∣ F) :
    pair F z r = (r.factorial:ℂ)*z^r*eval z (hasseDeriv r F) ∧
    pair F z (r+1) = ((r+1).factorial:ℂ)*z^r*
      (z*eval z (hasseDeriv (r+1) F) + (r:ℂ)/2 * eval z (hasseDeriv r F)) := by
  obtain ⟨G,rfl⟩ := hd
  have he := complex_shift z r 0 G
  rw [zero_add,hasseDeriv_zero,LinearMap.id_apply] at he
  have hh := complex_shift z r 1 G
  rw [add_comm 1,hasseDeriv_one] at hh
  rw [he,hh]
  exact ⟨leading_pair hz _ _,next_pair hz _ _⟩

end
end XII.Frame
