import Arithmetic.Resultant

/-! The derivative factor and the distinct-order factors of the
conjugate product. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def selfNorm (d : ℕ) := ∏ z ∈ primitiveRoots d ℂ, ‖eval z (exceptRoot d z)‖

variable {d D : ℕ} {f : ℕ → ℕ} {z : ℂ}

theorem self_pos (hd : 0 < d) : 0 < selfNorm d := by
  apply prod_pos
  intro z hz
  have hw := (mem_primitiveRoots hd).mp hz
  refine norm_pos_iff.mpr fun h => ?_
  have he : eval z (window z (d*d)) = 0 := IsRoot.dvd h (exceptRoot_dvd hd hw)
  rw [window_at (hw.ne_zero hd.ne') (Nat.mul_pos hd hd)] at he
  exact one_ne_zero he

theorem self_upper (hd : 0 < d) : selfNorm d ≤ (d:ℝ)^d.totient := by
  obtain ⟨Q,hQ⟩ := cyclotomic.dvd_X_pow_sub_one d ℤ
  have he (z : ℂ) (hz : IsPrimitiveRoot z d) :
      ‖eval z (exceptRoot d z)‖ * ‖aeval z Q‖ = d := by
    have hh : exceptRoot d z * Q.map toC = slope z d := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero z)
      rw [← mul_assoc,exceptRoot_eq hd hz,← map_cyclotomic d toC,← Polynomial.map_mul,
        ← hQ,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one,
        slope_mul,hz.pow_eq_one,_root_.map_one]
    rw [← eval_toC,← norm_mul,← eval_mul,hh,slope_norm (primitive_norm hd hz)]
  have hn : ¬cyclotomic d ℤ ∣ Q := by
    let z := Complex.exp (2 * Real.pi * Complex.I / d)
    have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [cyclo_dvd_iff hd hz]
    intro h
    have hi := he z hz
    rw [h,norm_zero,mul_zero] at hi
    exact (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0) hi.symm
  refine (le_mul_of_one_le_right (self_pos hd).le (product_one_le hd hn)).trans_eq ?_
  rw [selfNorm,← prod_mul_distrib,← Complex.card_primitiveRoots,← prod_const]
  exact prod_congr rfl fun z hz => he z ((mem_primitiveRoots hd).mp hz)

theorem side_product (D d : ℕ) (f : ℕ → ℕ) :
    sideNorm D d f = selfNorm d ^ f d * ∏ e ∈ (Icc 1 D).erase d, crossNorm d e ^ f e := by
  simp only [sideNorm,side,eval_mul,eval_pow,norm_mul,norm_pow,prod_mul_distrib,
    others,eval_prod,norm_prod,selfNorm,crossNorm,← prod_pow]
  congr 1
  exact prod_comm

theorem log_side (hd : d ∈ Icc 1 D) (f : ℕ → ℕ) :
    Real.log (sideNorm D d f) ≤ (f d:ℝ) * (d.totient * Real.log d) +
      ∑ e ∈ (Icc 1 D).erase d, (f e:ℝ) *
        (downCost d e * e.totient + downCost e d * d.totient) := by
  have hd0 := (mem_Icc.mp hd).1
  have hs := Real.log_le_log (self_pos hd0) (self_upper hd0)
  rw [Real.log_pow] at hs
  have hc : ∀ i ∈ (Icc 1 D).erase d, crossNorm d i ^ f i ≠ 0 :=
    fun i hi => pow_ne_zero _ (cross_pos hd0 (mem_Icc.mp (mem_of_mem_erase hi)).1
      (Ne.symm (mem_erase.mp hi).1)).ne'
  rw [side_product,Real.log_mul (pow_ne_zero _ (self_pos hd0).ne')
    (prod_ne_zero_iff.mpr hc),Real.log_pow,Real.log_prod _ _ hc]
  refine add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  apply sum_le_sum
  intro e he
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left (log_cross hd0 (mem_Icc.mp (mem_of_mem_erase he)).1
    (Ne.symm (mem_erase.mp he).1)) (by positivity)

end
end Arithmetic
