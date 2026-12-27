import XII.UnitProduct
import Arithmetic.MomentDerivative

/-! At a primitive Q root the first free Hasse value has multiplier Φ′^r. The next reduction can use Q^(r+1). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {Q s t D r j : ℕ} {H G V U : ℤ[X]} {z : ℂ} {m : ℕ → ℕ}

theorem derivative_scalar (hq : 0 < Q) :
    ScalarIn (cyclotomic Q ℤ) (derivative (cyclotomic Q ℤ)) Q := by
  obtain ⟨B,hB⟩ := cyclotomic.dvd_X_pow_sub_one Q ℤ
  have he := congrArg (fun T => X * derivative T) hB
  simp only [map_sub,derivative_X_pow,derivative_one,sub_zero,derivative_mul,C_eq_natCast,
    ← mul_assoc] at he
  rw [mul_comm X (Q:ℤ[X]),mul_assoc,← pow_succ',Nat.sub_add_cancel hq] at he
  refine ⟨X*derivative B - (Q:ℤ[X])*B,X*B,?_⟩
  linear_combination (Q:ℤ[X])*hB - he

theorem derivative_ne (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) :
    aeval z (derivative (cyclotomic Q ℤ)) ≠ 0 := by
  obtain ⟨A,hA⟩ := scalar_iff.mp (derivative_scalar hq)
  rw [cyclo_dvd_iff hq hz,_root_.map_sub,map_natCast,_root_.map_mul,sub_eq_zero] at hA
  exact left_ne_zero_of_mul (hA.symm.trans_ne (by exact_mod_cast hq.ne'))

theorem complex_shift (z : ℂ) (r i : ℕ) (H : ℂ[X]) :
    eval z (hasseDeriv (i+r) ((X-C z)^r * H)) = eval z (hasseDeriv i H) := by
  rw [← taylor_coeff]
  have h := _root_.map_mul (taylorAlgHom z) ((X-C z)^r) H
  rw [_root_.map_pow,_root_.map_sub,taylorAlgHom_apply,taylorAlgHom_apply,
    taylor_X,taylorAlgHom_apply,taylor_C,add_sub_cancel_right,taylorAlgHom_apply] at h
  rw [h,coeff_X_pow_mul,taylor_coeff]

theorem top_jet (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) (r : ℕ) (H : ℤ[X]) :
    aeval z (hasseDeriv r (cyclotomic Q ℤ^r * H)) =
      aeval z (derivative (cyclotomic Q ℤ))^r * aeval z H := by
  have hh : (X-C z) ∣ (cyclotomic Q ℤ).map toC := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_toC]
    exact (cyclo_dvd_iff hq hz _).mp dvd_rfl
  obtain ⟨A,hA⟩ := hh
  have he : aeval z (derivative (cyclotomic Q ℤ)) = eval z A := by
    rw [← eval_toC,← derivative_map,hA,derivative_mul,derivative_X_sub_C]
    simp
  rw [← eval_toC,← hasse_map,Polynomial.map_mul,Polynomial.map_pow,hA,mul_pow,
    mul_assoc,he,← eval_toC H]
  have hu := complex_shift z r 0 (A^r * H.map toC)
  simpa only [zero_add,hasseDeriv_zero,LinearMap.id_apply,eval_mul,eval_pow] using hu

theorem jet_zero (hq : 0 < Q) (hz : IsPrimitiveRoot z Q)
    (hH : cyclotomic Q ℤ ^ r ∣ H) (hj : j < r) :
    aeval z (hasseDeriv j H) = 0 :=
  (cyclo_dvd_pow hq H).mp hH z hz j hj

def derivativeCap (Q : ℕ) : ℝ :=
  1 + ∑ z ∈ primitiveRoots Q ℂ, ‖aeval z (derivative (cyclotomic Q ℤ))‖

theorem derivativeCap_ge (Q : ℕ) : 1 ≤ derivativeCap Q :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)

theorem derivative_le (hq : 0 < Q) (hz : IsPrimitiveRoot z Q) :
    ‖aeval z (derivative (cyclotomic Q ℤ))‖ ≤ derivativeCap Q :=
  (single_le_sum (f:=fun z => ‖aeval z (derivative (cyclotomic Q ℤ))‖)
    (fun _ _ => norm_nonneg _) ((mem_primitiveRoots hq).mpr hz)).trans
      (le_add_of_nonneg_left zero_le_one)

end
end XII
