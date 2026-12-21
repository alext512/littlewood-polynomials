import Arithmetic.InverseDFT
import Arithmetic.Resultant

/-! The half-unit coefficient error costs at most d/2 at every
root. Reduction of the integral preimage uses degree below φ(d). -/
namespace Arithmetic
open Finset Polynomial
open scoped ComplexConjugate
noncomputable section

variable {d n c : ℕ} {f : ℂ → ℂ} {P : ℤ[X]} {A : ℝ[X]}

theorem nearest_poly (h : A.natDegree < n) :
    ∃ J : ℤ[X], J.natDegree < n ∧
      ∀ i, |(J.map toReal - A).coeff i| ≤ 1/2 := by
  let f := fun i => round (A.coeff i)
  have hj : (wordPoly ℤ n f).natDegree < n := (word_degree n f).trans_lt (by omega)
  refine ⟨wordPoly ℤ n f,hj,?_⟩
  intro i
  rw [coeff_sub,coeff_map]
  by_cases hi : i < n
  · rw [word_coeff _ hi,abs_sub_comm]
    exact abs_sub_round (A.coeff i)
  · rw [coeff_eq_zero_of_natDegree_lt (hj.trans_le (not_lt.mp hi)),
      coeff_eq_zero_of_natDegree_lt (h.trans_le (not_lt.mp hi)),map_zero,sub_zero,abs_zero]
    norm_num

theorem nearest_DFT (hd : 0 < d) (hf : ∀ z, IsPrimitiveRoot z d → conj (f z) = f (conj z)) :
    ∃ J : ℤ[X], J.natDegree < d ∧ ∀ z, IsPrimitiveRoot z d →
      ‖aeval z J - f z‖ ≤ (d:ℝ)/2 := by
  obtain ⟨B,hB,hf'⟩ := inverseDFT_spec hd hf
  obtain ⟨J,hJ,hE⟩ := nearest_poly hB
  refine ⟨J,hJ,fun z hz => ?_⟩
  have he := (real_coeff_bound hE).eval
    ((natDegree_map_le.trans (natDegree_sub_le _ _)).trans_lt
    (max_lt (natDegree_map_le.trans_lt hJ) hB)) (primitive_norm hd hz)
  rwa [Polynomial.map_sub,rC_toReal,hf',eval_sub,eval_toC,inverseDFT_at hd hz.pow_eq_one,
    if_pos ((mem_primitiveRoots hd).mpr hz),mul_one_div] at he

theorem preimage_round (hd : 0 < d) (h : ScalarIn (cyclotomic d ℤ) P c) (hc : 0 < c)
    (A : ℝ[X]) :
    ∃ R : ℤ[X], R.natDegree < d.totient ∧
      ∀ z, IsPrimitiveRoot z d →
        ‖aeval z (2 * P * R) - eval z (A.map rC)‖ ≤ (c:ℝ) * d := by
  let f := fun z => eval z (A.map rC) / (2 * (c:ℂ))
  have hf : ∀ z, IsPrimitiveRoot z d → conj (f z) = f (conj z) := by
    intro z _
    rw [show f z = _ from rfl,map_div₀,real_conjugate,_root_.map_mul,map_ofNat,map_natCast]
  obtain ⟨J,_,he⟩ := nearest_DFT hd hf
  obtain ⟨U,hU⟩ := h.value
  let R := (U * J) %ₘ cyclotomic d ℤ
  refine ⟨R,rem_degree hd _,fun z hz => ?_⟩
  have hh : aeval z (2 * P * R) - eval z (A.map rC) =
      (2 * (c:ℂ)) * (aeval z J - f z) := by
    have hu := hU z hz hd
    rw [eval_toC,eval_toC] at hu
    have hx : aeval z R = aeval z (U*J) := by
      rw [← eval_toC,← eval_toC]
      exact eval_rem toC _ hd hz
    rw [_root_.map_mul,_root_.map_mul,map_ofNat,hx,_root_.map_mul,mul_assoc 2,
      ← mul_assoc (aeval z P),hu,mul_sub]
    unfold f
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (by exact_mod_cast hc.ne' : (c:ℂ) ≠ 0))]
    ring
  rw [hh,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left (he z hz) (Nat.cast_nonneg (α := ℝ) c)]

end
end Arithmetic
