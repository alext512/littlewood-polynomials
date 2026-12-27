import LocalXII.Jets

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {P : ℂ[X]} {l j : ℕ} {z : ℂ}

theorem eval_flip (nz : z ≠ 0) (deg : P.natDegree ≤ l) :
    eval z (reflect l P) = z^l * eval z⁻¹ P := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero nz)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ l P deg
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero _ nz)] at he
  rw [mul_comm]
  exact he

theorem flip_linear (nz : z ≠ 0) (j : ℕ) :
    reflect j ((X-C z⁻¹)^j) = C ((-z⁻¹)^j) * (X-C z)^j := by
  have one : reflect 1 (X-C z⁻¹) = C (-z⁻¹) * (X-C z) := by
    rw [reflect_sub,reflect_one_X,reflect_C,pow_one,_root_.map_neg,mul_sub,
      neg_mul,neg_mul,← _root_.map_mul,inv_mul_cancel₀ nz,_root_.map_one]
    ring
  induction j with
  | zero => simp
  | succ k ih =>
    have deg : ((X-C z⁻¹)^k).natDegree ≤ k := by
      rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    rw [pow_succ,reflect_mul _ _ deg (by rw [natDegree_X_sub_C]),ih,one,pow_succ,
      _root_.map_mul,pow_succ]
    ring

/-- Grade-l reversal on the first possible jet, Part D (7). Multiplication
by the requested sign acts separately through jet_C_mul. -/
theorem reversed_jet (nz : z ≠ 0) (pre : (X-C z⁻¹)^j ∣ P) (deg : P.natDegree ≤ l)
    (wide : 2*j ≤ l) :
    jet z j (reflect l P) = (-1:ℂ)^j * z^(l-2*j) * jet z⁻¹ j P := by
  obtain ⟨A,rfl⟩ := pre
  have powdeg : ((X-C z⁻¹)^j).natDegree = j := by
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
  have qa : A.natDegree ≤ l-j := by
    by_cases zero : A = 0
    · simp [zero]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) zero,powdeg] at deg
    omega
  have e := reflect_mul _ _ powdeg.le qa
  rw [Nat.add_sub_of_le (by omega : j ≤ l)] at e
  rw [e,flip_linear nz,mul_assoc,jet_C_mul,jet_factor,jet_factor,eval_flip nz qa]
  rw [show l-j = j+(l-2*j) by omega,pow_add,neg_pow,inv_pow]
  have t := inv_mul_cancel₀ (pow_ne_zero j nz)
  linear_combination (-1:ℂ)^j * z^(l-2*j) * eval z⁻¹ A * t

theorem reversed_at_one (pre : (X-1)^j ∣ P) (deg : P.natDegree ≤ l)
    (wide : 2*j ≤ l) :
    jet 1 j (reflect l P) = (-1:ℂ)^j * jet 1 j P := by
  simpa only [one_pow,mul_one,inv_one] using
    reversed_jet one_ne_zero (j:=j) (by simpa using pre) deg wide

end
end LocalXII
