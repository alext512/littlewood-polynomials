import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform inverse estimate for a matrix close to the identity.
Use the actual inverse and the supremum operator norm. -/
namespace Arithmetic.Legendre
open Matrix Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {s : ℝ}

structure SmallError (A : Matrix ι ι ℂ) (s : ℝ) : Prop where
  nonneg : 0 ≤ s
  error : ∀ i j, ‖(A-1) i j‖ ≤ s
  small : Fintype.card ι * s ≤ 1/2

namespace SmallError

theorem row (h : SmallError A s) (x : ι → ℂ) (i : ι) :
    ‖(A.mulVec x - x) i‖ ≤ s * ∑ j, ‖x j‖ := by
  have he : A.mulVec x - x = (A-1).mulVec x := by rw [sub_mulVec,one_mulVec]
  rw [he,mulVec,dotProduct,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h.error i j) (norm_nonneg _)

theorem half (h : SmallError A s) (x : ι → ℂ) :
    ‖A.mulVec x - x‖ ≤ ‖x‖/2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hh : ∑ j, ‖x j‖ ≤ Fintype.card ι * ‖x‖ := by
    refine (sum_le_card_nsmul _ _ ‖x‖ fun j _ => norm_le_pi_norm x j).trans_eq ?_
    rw [card_univ,nsmul_eq_mul]
  refine (h.row x i).trans ((mul_le_mul_of_nonneg_left hh h.nonneg).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h.small (norm_nonneg x)]

theorem lower (h : SmallError A s) (x : ι → ℂ) :
    ‖x‖ ≤ 2 * ‖A.mulVec x‖ := by
  have he := norm_sub_norm_le x (A.mulVec x)
  rw [norm_sub_rev] at he
  linarith only [he,h.half x]

theorem unit (h : SmallError A s) : IsUnit A := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hh := h.lower (x-y)
  rw [mulVec_sub,he,sub_self,norm_zero,mul_zero] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

theorem solve (h : SmallError A s) (y : ι → ℂ) :
    A.mulVec ((A⁻¹).mulVec y) = y := by
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.unit),one_mulVec]

theorem inverse_bound (h : SmallError A s) (y : ι → ℂ) :
    ‖(A⁻¹).mulVec y‖ ≤ 2*‖y‖ := by
  have he := h.lower ((A⁻¹).mulVec y)
  rwa [h.solve] at he

theorem opNorm (h : SmallError A s) :
    ‖(A⁻¹).mulVecLin.toContinuousLinearMap‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h.inverse_bound

end SmallError
end
end Arithmetic.Legendre
