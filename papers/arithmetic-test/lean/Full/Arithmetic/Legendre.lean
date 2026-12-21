import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Shifted Legendre polynomials from the three-term recurrence. -/
namespace Arithmetic.Legendre
open Polynomial
noncomputable section

def coord : ℝ[X] := C 2 * X - 1

def raw : ℕ → ℝ[X]
  | 0 => 1
  | 1 => coord
  | n+2 => C ((n:ℝ)+2)⁻¹ *
    (C (2*(n:ℝ)+3) * (coord * raw (n+1)) - C ((n:ℝ)+1) * raw n)

def normFactor (n : ℕ) := Real.sqrt (2*(n:ℝ)+1)

def L (n : ℕ) := C (normFactor n) * raw n

theorem recurrence (n : ℕ) :
    C ((n:ℝ)+2) * raw (n+2) =
      C (2*(n:ℝ)+3) * (coord * raw (n+1)) - C ((n:ℝ)+1) * raw n := by
  rw [raw,← mul_assoc,← map_mul,mul_inv_cancel₀ (by positivity),map_one,one_mul]

theorem recurrence_eval (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2) * eval x (raw (n+2)) =
      (2*(n:ℝ)+3) * ((2*x-1) * eval x (raw (n+1))) - ((n:ℝ)+1) * eval x (raw n) := by
  have he := congrArg (eval x) (recurrence n)
  simpa only [coord,eval_sub,eval_mul,eval_C,eval_X,eval_one] using he

theorem coord_degree : coord.natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp))

theorem raw_degree_le (n : ℕ) : (raw n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [raw]
  | one => exact coord_degree
  | more n hn hs =>
    rw [raw]
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans ((Nat.add_le_add coord_degree hs).trans (by omega)))
    · exact (natDegree_C_mul_le _ _).trans (hn.trans (by omega))

theorem normFactor_pos (n : ℕ) : 0 < normFactor n := by unfold normFactor; positivity

theorem L_eval (n : ℕ) (x : ℝ) :
    eval x (L n) = normFactor n * eval x (raw n) := by rw [L,eval_mul,eval_C]

theorem central_step (n : ℕ) :
    ((n:ℝ)+1) * ((2*(n+1)).choose (n+1):ℝ) =
      (2*(n:ℝ)+1) * 2 * ((2*n).choose n:ℝ) := by
  have he := Nat.succ_mul_choose_eq (2*n) n
  have hu : (n+1) * ((2*(n+1)).choose (n+1)) =
      (2*n+1) * 2 * ((2*n).choose n) := by
    rw [show 2*(n+1) = 2*n+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half]
    simp only [Nat.succ_eq_add_one,Nat.choose_symm_half] at he
    rw [mul_add,mul_comm (n+1),← he]
    ring
  exact_mod_cast hu

theorem raw_coeff (n : ℕ) : (raw n).coeff n = ((2*n).choose n:ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [raw]
  | one => norm_num [raw,coord,coeff_one]
  | more n _ hs =>
    have he := congrArg (·.coeff (n+2)) (recurrence n)
    dsimp only at he
    rw [coeff_C_mul,coeff_sub,coeff_C_mul,coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((raw_degree_le n).trans_lt (by omega)),
      coord,sub_mul,one_mul,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul,hs,
      coeff_eq_zero_of_natDegree_lt ((raw_degree_le (n+1)).trans_lt (by omega))] at he
    have hc := central_step (n+1)
    rw [Nat.cast_add,Nat.cast_one] at hc
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    linarith only [he,hc]

theorem L_coeff (n : ℕ) : (L n).coeff n = normFactor n * ((2*n).choose n:ℝ) := by
  rw [L,coeff_C_mul,raw_coeff]

theorem L_positive (n : ℕ) : 0 < (L n).coeff n := by
  rw [L_coeff]
  exact mul_pos (normFactor_pos _) (by exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n))

theorem L_degree (n : ℕ) : (L n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_C_mul_le _ _).trans (raw_degree_le n)) (L_positive n).ne'

theorem L_leading (n : ℕ) :
    (L n).leadingCoeff = Real.sqrt (2*(n:ℝ)+1) * ((2*n).choose n:ℝ) := by
  rw [leadingCoeff,L_degree,L_coeff,normFactor]

end
end Arithmetic.Legendre
