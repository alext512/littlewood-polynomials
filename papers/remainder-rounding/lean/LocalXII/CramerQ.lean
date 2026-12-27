import LocalXII.InvertQ
import SignReserve.Rational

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
theorem cramer_solution (hp : P.Monic) (deg : U.natDegree < P.natDegree)
    (d : P ∣ (a:ℤ[X]) - U * G) (i : Fin P.natDegree) :
    ((mult P G).updateCol i (vec P a)).det = (mult P G).det * U.coeff i.val := by
  rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,
    ← ticket_eq hp deg d,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul]
  rfl

theorem solved_size (hp : P.Monic) (deg : U.natDegree < P.natDegree)
    (d : P ∣ (a:ℤ[X]) - U * G) (p : 0 < a) (a0 : a ≤ 2^b)
    (mat : ∀ i j, |mult P G i j| ≤ 2^b) :
    Bits (minorBits P.natDegree b) U := by
  rw [bits_iff]
  intro i
  by_cases lo : i < P.natDegree
  · let t : Fin P.natDegree := ⟨i,lo⟩
    have det := nonsingular hp d p
    have rhs : ∀ j, |vec P a j| ≤ 2^b := by
      intro j
      rw [vec,show (a:ℤ[X]) = C (a:ℤ) by rw [map_natCast],coeff_C]
      split
      · rw [abs_of_nonneg (by positivity : 0 ≤ (a:ℤ))]; exact_mod_cast a0
      · rw [abs_zero]; positivity
    have est := int_minor_bound ((mult P G).updateCol t (vec P a)) (b:=b) (by
      intro j k
      by_cases h : k = t
      · subst k; simpa using rhs j
      · simpa [Matrix.updateCol,h,Function.update_of_ne h] using mat j k)
    rw [Fintype.card_fin,cramer_solution hp deg d,abs_mul] at est
    exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs det)).trans est
  · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_le (le_of_not_gt lo)),abs_zero]
    positivity

end Cost

end
end LocalXII
