import LocalXII.ExampleGcd
import SignReserve.Column

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Demo
open scoped Classical

theorem twin (a b : ℕ) :
    base ∣ X^(2*a+b) - (X^b + (a:ℤ[X])*(X^2-1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have u : base ∣ (1-X^2:ℤ[X]) * ((1-X^b) + (a:ℤ[X])*(1-X^2)) := by
      rw [base,mul_comm (1-X)]
      exact mul_dvd_mul (dvd_refl _) (dvd_add (power_law _ _) (dvd_mul_of_dvd_right (power_law _ _) _))
    convert dvd_add (dvd_mul_of_dvd_right ih (X^2)) u using 1
    rw [show 2*(a+1)+b = 2+(2*a+b) by omega,pow_add,Nat.cast_succ]
    ring

theorem even_odd (a b : ℕ) (hb : b ≤ 1) :
    X^(2*a+b) %ₘ base = X^b+(a:ℤ[X])*(X^2-1) := by
  have sm : (X^b + (a:ℤ[X]) * (X^2-1)).natDegree < base.natDegree := by
    rw [base_degree]
    apply (natDegree_add_le _ _).trans_lt
    rw [natDegree_X_pow]
    refine max_lt (by omega) ?_
    apply natDegree_mul_le.trans_lt
    have d := natDegree_sub_le (X^2:ℤ[X]) 1
    simp only [natDegree_X_pow,natDegree_one] at d
    rw [natDegree_natCast]
    omega
  rw [modByMonic_eq_of_dvd_sub base_monic (twin a b)]
  exact (modByMonic_eq_self_iff base_monic).mpr
    (degree_le_natDegree.trans_lt ((WithBot.coe_lt_coe.mpr sm).trans_eq
       (degree_eq_natDegree base_monic.ne_zero).symm))

theorem literal_column (a b : ℕ) (hb : b ≤ 1) (i : Fin base.natDegree) :
    column base (2*a+b) i =
      (if i.val = b then 1 else 0) +
      (a:ℤ) * ((if i.val = 2 then 1 else 0) - (if i.val = 0 then 1 else 0)) := by
  rw [column,even_odd a b hb,coeff_add,coeff_X_pow,
    show (a:ℤ[X]) = C (a:ℤ) by simp,coeff_C_mul,coeff_sub,coeff_X_pow,coeff_one]

end Demo

end
end LocalXII
