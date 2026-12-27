import LocalXII.Jets
import XII.Factor

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {s D j : ℕ} {b : ℕ → ℕ} {z : ℂ}

/-- X times the product rule for X^s-1, reducing X^s to 1 modulo Φ_s. -/
theorem derivative_cost (hs : 0 < s) :
    ScalarIn (cyclotomic s ℤ) (derivative (cyclotomic s ℤ)) s := by
  obtain ⟨R,e⟩ := cyclotomic.dvd_X_pow_sub_one s ℤ
  have t := congrArg derivative e
  rw [_root_.map_sub,derivative_X_pow,derivative_one,sub_zero,derivative_mul,
    show C (s:ℤ) = (s:ℤ[X]) by simp] at t
  refine ⟨X * derivative R - (s:ℤ[X]) * R,X * R,?_⟩
  calc
    _ = X * (derivative (cyclotomic s ℤ) * R + cyclotomic s ℤ * derivative R)
        - (s:ℤ[X]) * (cyclotomic s ℤ * R) := by ring
    _ = _ := by
      rw [← t,← e,← mul_assoc,mul_comm X,mul_assoc,← pow_succ',Nat.sub_add_cancel hs]
      ring

def fee (b : ℕ → ℕ) (D s : ℕ) := s^(b s) * ∏ t ∈ Icc 1 D, F167.factor b s t

def generator (b : ℕ → ℕ) (D s : ℕ) :=
  derivative (cyclotomic s ℤ)^(b s) *
    ∏ t ∈ (Icc 1 D).erase s, cyclotomic t ℤ ^ b t

theorem fee_cast (b : ℕ → ℕ) (D s : ℕ) :
    (fee b D s:ℝ) = (s:ℝ)^(b s) * cross b D s := by
  simp only [fee,cross,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod]

theorem fee_pos (hs : 0 < s) (b : ℕ → ℕ) (D : ℕ) : 0 < fee b D s := by
  have h : (0:ℝ) < fee b D s := by rw [fee_cast]; exact mul_pos (by positivity) (F167.cross_pos _ _ _)
  exact_mod_cast h

theorem generator_cost (b : ℕ → ℕ) (hs : s ∈ Icc 1 D) :
    ScalarIn (cyclotomic s ℤ) (generator b D s) (fee b D s) :=
  ((derivative_cost (mem_Icc.mp hs).1).pow (b s)).mul (XII.row_scalar b hs)

theorem layer_jet (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s) (b : ℕ → ℕ) (Q : ℤ[X]) :
    jet z (b s) ((layers D b * Q).map toC) =
      eval z ((generator b D s).map toC) * eval z (Q.map toC) := by
  rw [Polynomial.map_mul,layers_at hs,mul_assoc,
    jet_mul_pow _ _ (primitive_eval (mem_Icc.mp hs).1 hz),eval_mul,
    generator,Polynomial.map_mul,Polynomial.map_pow,← derivative_map,map_cyclotomic,
    eval_mul,eval_pow,mul_assoc]
  simp only [others,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]

/-- Every step of (6), via a multiplier of degree below φ(s). -/
theorem integral_step (hs : s ∈ Icc 1 D) (b : ℕ → ℕ) (U : ℤ[X]) :
    ∃ R : ℤ[X], R.natDegree < s.totient ∧
      ∀ z, IsPrimitiveRoot z s →
        jet z (b s) ((layers D b * R).map toC) = (fee b D s:ℂ) * eval z (U.map toC) := by
  have pos := (mem_Icc.mp hs).1
  obtain ⟨Q,hQ⟩ := (generator_cost b hs).value
  refine ⟨(Q*U) %ₘ cyclotomic s ℤ,rem_degree pos _,fun z hz => ?_⟩
  rw [layer_jet hs hz,eval_rem toC _ pos hz,Polynomial.map_mul,eval_mul,← mul_assoc,hQ z hz pos]

end
end LocalXII
