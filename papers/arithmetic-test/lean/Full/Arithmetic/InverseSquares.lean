import Arithmetic.InverseNorm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The inverse also has Euclidean operator norm at most two,
stated on sums of squared entry magnitudes. -/
namespace Arithmetic.Legendre
open Matrix Finset
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {s : ℝ}

theorem SmallError.squared (h : SmallError A s) (x : ι → ℂ) :
    ∑ i, ‖(A.mulVec x - x) i‖^2 ≤ (∑ i, ‖x i‖^2) / 4 := by
  let N := (Fintype.card ι:ℝ)
  let Z := ∑ i, ‖x i‖^2
  have hn : 0 ≤ N := by unfold N; positivity
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hh : (∑ i, ‖x i‖)^2 ≤ N * Z := by
    simpa [N,Z] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖x i‖)
  calc _
      ≤ ∑ _i : ι, (s * ∑ j, ‖x j‖)^2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h.row x i) _
    _ = N * (s^2 * (∑ i, ‖x i‖)^2) := by rw [sum_const,card_univ,nsmul_eq_mul,mul_pow]
    _ ≤ N * (s^2 * (N * Z)) := by gcongr
    _ = (N*s)^2 * Z := by ring
    _ ≤ (1/2:ℝ)^2 * Z := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hn h.nonneg) h.small 2) hz
    _ = _ := by change _ = Z/4; ring

theorem SmallError.euclidean (h : SmallError A s) (y : ι → ℂ) :
    ∑ i, ‖((A⁻¹).mulVec y) i‖^2 ≤ 4 * ∑ i, ‖y i‖^2 := by
  let x := (A⁻¹).mulVec y
  have he := h.squared x
  rw [show A.mulVec x = y from h.solve y] at he
  have hu : ∑ i, ‖x i‖^2 ≤ 2 * ∑ i, ‖y i‖^2 + 2 * ∑ i, ‖(y-x) i‖^2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hl := norm_sub_norm_le (x i) (y i)
    rw [norm_sub_rev] at hl
    have hh := pow_le_pow_left₀ (norm_nonneg (x i))
      (show ‖x i‖ ≤ ‖y i‖ + ‖y i-x i‖ by linarith) 2
    rw [Pi.sub_apply]
    nlinarith only [hh,sq_nonneg (‖y i‖-‖y i-x i‖)]
  change ∑ i, ‖x i‖^2 ≤ _
  linarith only [hu,he]

end
end Arithmetic.Legendre
