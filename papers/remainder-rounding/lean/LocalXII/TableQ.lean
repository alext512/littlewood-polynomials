import LocalXII.ProductQ
import LocalXII.EquationsD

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
def mult (P G : ℤ[X]) : Matrix (Fin P.natDegree) (Fin P.natDegree) ℤ :=
  Matrix.of fun i j => ((X^j.val * G)%ₘ P).coeff i.val

def vec (P U : ℤ[X]) : Fin P.natDegree → ℤ := fun i => U.coeff i.val

theorem scalar_rem (hp : P.Monic) (a : ℤ) (U : ℤ[X]) :
    (C a * U)%ₘ P = C a * (U%ₘ P) := by
  by_cases e : P = 1
  · simp [e]
  have z := (natDegree_C_mul_le a _).trans_lt (natDegree_modByMonic_lt U hp e)
  rw [← rem_scale hp]
  exact (modByMonic_eq_self_iff hp).mpr
    (degree_le_natDegree.trans_lt (by rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast z))

theorem multiply (hp : P.Monic) (h : Input.Short P U) (G : ℤ[X]) :
    mult P G *ᵥ vec P U = vec P ((U*G)%ₘ P) := by
  have eq : pack P.natDegree U.coeff = U := by
    ext i
    exact pack_zeros _ h i
  funext i
  change (∑ j : Fin P.natDegree, ((X^j.val*G)%ₘ P).coeff i.val * U.coeff j.val) =
    ((U*G)%ₘ P).coeff i.val
  rw [Fin.sum_univ_eq_sum_range (fun j => ((X^j*G)%ₘ P).coeff i.val * U.coeff j)]
  conv_rhs => rw [← eq,pack,sum_mul,rems hp,finset_sum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc,scalar_rem hp,coeff_C_mul,mul_comm]

theorem mult_product (hp : P.Monic) (G U : ℤ[X]) :
    mult P G * mult P U = mult P (U*G) := by
  ext i j
  rw [Matrix.mul_apply]
  have h := congrFun (multiply hp (short_rem hp (X^j.val*U)) G) i
  have r : (((X^j.val*U)%ₘ P)*G)%ₘ P = (X^j.val*(U*G))%ₘ P := by
    apply modByMonic_eq_of_dvd_sub hp
    rw [← mul_assoc,← sub_mul]
    exact dvd_mul_of_dvd_left (residue hp _) _
  rw [r] at h
  exact h

end Cost

end
end LocalXII
