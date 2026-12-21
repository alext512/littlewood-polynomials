import Arithmetic.SeparateChanges
import Arithmetic.SymmetricMeans

/-! Reflection does not increase the largest conjugate error when
the means already have the requested symmetry. -/
namespace Arithmetic
open Finset Filter Polynomial
noncomputable section

variable {l k n d : ℕ} {a c : ℝ} {D H J : ℤ[X]} {W : ℝ[X]} {w : ℕ → ℝ}
variable {F A : ℂ[X]} {z : ℂ}

theorem eval_reflect_complex (hz : z ≠ 0) (h : F.natDegree ≤ l) :
    eval z (reflect l F) = z^l * eval z⁻¹ F := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ l F h
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv] at he
  rw [mul_comm]
  exact (div_eq_iff (pow_ne_zero _ hz)).mp he

theorem error_symmetry (hF : F.natDegree ≤ l)
    (he : 2*A = F + turn k l F)
    (hh : ∀ z, IsPrimitiveRoot z d → ‖eval z F‖ ≤ c) (hd : 0 < d) :
    ∀ z, IsPrimitiveRoot z d → ‖eval z A‖ ≤ c := by
  intro z hz
  have hu : ‖eval z (turn k l F)‖ = ‖eval z⁻¹ F‖ := by
    rw [turn,eval_mul,eval_C,eval_reflect_complex (hz.ne_zero hd.ne') hF,norm_mul,norm_mul,
      norm_pow,norm_pow,primitive_norm hd hz,one_pow,one_mul]
    simp
  have he' := congrArg (eval z) he
  rw [eval_mul,eval_ofNat,eval_add] at he'
  have hl := norm_add_le (eval z F) (eval z (turn k l F))
  rw [hu,← he',norm_mul,Complex.norm_ofNat] at hl
  linarith [hh z hz,hh _ hz.inv]

theorem error_average (hJ : J.natDegree ≤ l) (hW : W.natDegree ≤ l)
    (he : 2*D = J + turn k l J) (hw : turn k l W = W)
    (hh : ∀ z, IsPrimitiveRoot z d → ‖eval z ((J.map toReal - W).map rC)‖ ≤ c)
    (hd : 0 < d) :
    ∀ z, IsPrimitiveRoot z d → ‖eval z ((D.map toReal - W).map rC)‖ ≤ c := by
  have hb := natDegree_map_le (f := rC) |>.trans
    ((natDegree_sub_le (J.map toReal) W).trans (max_le (natDegree_map_le.trans hJ) hW))
  refine error_symmetry (k := k) hb ?_ hh hd
  rw [← turn_map,turn_sub,hw,← Polynomial.map_add,← turn_map]
  have h := congrArg (Polynomial.map toReal) he
  rw [Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_add] at h
  rw [← add_sub_add_comm,← h,← two_mul,← mul_sub,Polynomial.map_mul,Polynomial.map_ofNat]

theorem word_reflects (hw : Reflects n k w) :
    turn k (n-1) (wordPoly ℝ n w) = wordPoly ℝ n w := by
  rw [turn,word_reflect,wordPoly,wordPoly,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hw i (mem_range.mp hi),_root_.map_mul,← mul_assoc,← mul_assoc,
    ← _root_.map_mul,sign_sq,_root_.map_one,one_mul]

end
end Arithmetic
