import Arithmetic.Windows

/-! A polynomial modulus of continuity on the real unit interval via
the elementary parametrization x = (z+2+z⁻¹)/4 of the unit circle. -/
namespace Arithmetic
open Finset Polynomial
open scoped ComplexConjugate
noncomputable section

def arc (z : ℂ) := (z+2+z⁻¹)/4
def wave (z : ℂ) (i : ℕ) := z^i + z⁻¹^i

variable {z w : ℂ} {x y : ℝ} {i j : ℕ}

theorem unit_ne (hz : ‖z‖ = 1) : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)

theorem unit_inverse (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]

theorem arc_real (hz : ‖z‖ = 1) : arc z = (((z.re+1)/2 : ℝ) : ℂ) := by
  rw [arc,unit_inverse hz,add_right_comm,Complex.add_conj]
  push_cast
  ring

theorem arc_mem (hz : ‖z‖ = 1) : ∃ t ∈ Set.Icc (0:ℝ) 1, arc z = (t:ℂ) := by
  have he := abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)
  exact ⟨_,⟨by linarith,by linarith⟩,arc_real hz⟩

theorem arc_onto (hx : x ∈ Set.Icc (0:ℝ) 1) : ∃ z, ‖z‖ = 1 ∧ arc z = x := by
  let t := 2*x-1
  let z : ℂ := ⟨t,Real.sqrt (1-t^2)⟩
  have ht : 0 ≤ 1-t^2 := by unfold t; nlinarith [hx.1,hx.2]
  have hz : ‖z‖ = 1 := by
    have hh : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      change t*t + Real.sqrt (1-t^2) * Real.sqrt (1-t^2) = 1
      rw [← sq,← sq,Real.sq_sqrt ht]
      ring
    nlinarith [norm_nonneg z]
  refine ⟨z,hz,?_⟩
  rw [arc_real hz]
  congr 1
  change (t+1)/2 = x
  unfold t
  ring

theorem unit_pow_sub (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i : ℕ) :
    ‖z^i-w^i‖ ≤ (i:ℝ) * ‖z-w‖ := by
  rw [← geom_sum₂_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [norm_mul,norm_pow,hz,hw]

theorem wave_sub (hz : z ≠ 0) (hw : w ≠ 0) (i : ℕ) :
    wave z i - wave w i = (z^i-w^i) * (1-(z⁻¹*w⁻¹)^i) := by
  rw [wave,wave,mul_pow,inv_pow,inv_pow]
  field_simp
  ring

theorem wave_lip (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (i : ℕ) :
    ‖wave z i - wave w i‖ ≤ 4 * (i:ℝ)^2 * ‖arc z - arc w‖ := by
  have ht : ‖z⁻¹*w⁻¹‖ = 1 := by rw [norm_mul,norm_inv,norm_inv,hz,hw,inv_one,one_mul]
  have he := unit_pow_sub (z := 1) norm_one ht i
  rw [one_pow] at he
  have ha : (z-w) * (1-z⁻¹*w⁻¹) = 4 * (arc z - arc w) := by
    have he := wave_sub (unit_ne hz) (unit_ne hw) 1
    rw [pow_one,pow_one,pow_one] at he
    rw [← he,wave,wave,arc,arc]
    ring
  rw [wave_sub (unit_ne hz) (unit_ne hw),norm_mul]
  refine (mul_le_mul (unit_pow_sub hz hw i) he (norm_nonneg _) (by positivity)).trans_eq ?_
  calc _
      = (i:ℝ)^2 * ‖(z-w) * (1-z⁻¹*w⁻¹)‖ := by rw [norm_mul]; ring
    _ = _ := by rw [ha,norm_mul]; norm_num; ring

def pairWave (z : ℂ) (i k : ℕ) := z^i/z^k + z⁻¹^i/z⁻¹^k

theorem wave_of_pair (hz : z ≠ 0) (i k : ℕ) :
    pairWave z i k = if k ≤ i then wave z (i-k) else wave z (k-i) := by
  rw [pairWave]
  split_ifs with h
  · rw [wave,pow_sub₀ _ hz h,pow_sub₀ _ (inv_ne_zero hz) h,div_eq_mul_inv,div_eq_mul_inv]
  · have hi : i ≤ k := by omega
    rw [wave,pow_sub₀ _ hz hi,inv_pow_sub₀ hz hi,inv_pow,inv_pow,div_eq_mul_inv,div_eq_mul_inv,inv_inv]
    ring

theorem pairWave_lip (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {k : ℕ} (hi : i ≤ 2*k) :
    ‖pairWave z i k - pairWave w i k‖ ≤ 4 * (k:ℝ)^2 * ‖arc z - arc w‖ := by
  rw [wave_of_pair (unit_ne hz),wave_of_pair (unit_ne hw)]
  split_ifs <;> refine (wave_lip hz hw _).trans ?_ <;> gcongr <;> omega

end
end Arithmetic
