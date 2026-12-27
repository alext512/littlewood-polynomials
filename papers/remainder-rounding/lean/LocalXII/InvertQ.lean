import LocalXII.TableQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
open scoped Matrix
open Input
variable {U V J : ℤ[X]} {a : ℕ}
theorem mult_inverse (hp : P.Monic) (d : P ∣ (a:ℤ[X]) - U * G) :
    mult P G * mult P U = (a:ℤ) • (1 : Matrix (Fin P.natDegree) _ ℤ) := by
  rw [mult_product hp]
  ext i j
  have adj : (X^j.val*(U*G)) %ₘ P = (C (a:ℤ) * X^j.val) %ₘ P := by
    symm
    apply modByMonic_eq_of_dvd_sub hp
    rw [map_natCast,mul_comm (a:ℤ[X]),← mul_sub]
    exact dvd_mul_of_dvd_right d _
  have small : X^j.val %ₘ P = X^j.val := by
    apply (modByMonic_eq_self_iff hp).mpr
    rw [degree_eq_natDegree hp.ne_zero,degree_X_pow]
    exact_mod_cast j.isLt
  rw [mult,Matrix.of_apply,adj,scalar_rem hp,small,coeff_C_mul,coeff_X_pow,
    Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  simp [Fin.ext_iff,eq_comm]

theorem nonsingular (hp : P.Monic) (d : P ∣ (a:ℤ[X]) - U * G) (p : 0 < a) :
    (mult P G).det ≠ 0 := by
  have x := congrArg Matrix.det (mult_inverse hp d)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at x
  exact left_ne_zero_of_mul (x.trans_ne (by positivity))

theorem ticket_eq (hp : P.Monic) (deg : U.natDegree < P.natDegree)
    (d : P ∣ (a:ℤ[X]) - U * G) :
    mult P G *ᵥ vec P U = vec P a := by
  have t := multiply hp (U:=U)
    (fun _ hi => coeff_eq_zero_of_natDegree_lt (deg.trans_le hi)) G
  have eq := modByMonic_eq_of_dvd_sub hp d
  have ea : (a:ℤ[X])%ₘ P = a := by
    apply (modByMonic_eq_self_iff hp).mpr
    rw [degree_eq_natDegree hp.ne_zero]
    apply degree_le_natDegree.trans_lt
    rw [natDegree_natCast]
    exact_mod_cast ((Nat.zero_le _).trans_lt deg)
  rwa [← eq,ea] at t

end Cost

end
end LocalXII
