import Arithmetic.Delete

/-! Division of an integer polynomial by a moving linear factor. Its
action at zero on any integral sequence is one integer polynomial in the
root, independent of the chosen embedding. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def slope (z : ℂ) (i : ℕ) : ℂ[X] := ∑ j ∈ range i, X^j * C (z^(i-1-j))

def synthetic (P : ℤ[X]) (z : ℂ) : ℂ[X] :=
  ∑ i ∈ range (P.natDegree+1), C (toC (P.coeff i)) * slope z i

def tracePoly (P : ℤ[X]) (g : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (P.natDegree+1), C (P.coeff i) *
    ∑ j ∈ range i, X^(i-1-j) * C (g j)

theorem slope_mul (z : ℂ) (i : ℕ) : (X-C z) * slope z i = X^i-C (z^i) := by
  rw [mul_comm,slope]
  simp only [_root_.map_pow]
  exact geom_sum₂_mul X (C z) i

theorem synthetic_mul (P : ℤ[X]) (z : ℂ) :
    (X-C z) * synthetic P z = P.map toC - C (aeval z P) := by
  have he : aeval z P = ∑ i ∈ range (P.natDegree+1), toC (P.coeff i) * z^i := by
    rw [aeval_def,eval₂_eq_sum_range]; rfl
  have hp : P.map toC = ∑ i ∈ range (P.natDegree+1), C (toC (P.coeff i)) * X^i := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]
  rw [synthetic,mul_sum,hp,he,_root_.map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm,slope_mul,mul_sub,_root_.map_mul]

theorem synthetic_apply (P : ℤ[X]) (g : ℕ → ℤ) (z : ℂ) :
    drive (synthetic P z) (intSeq g) 0 = aeval z (tracePoly P g) := by
  simp only [synthetic,slope,tracePoly,drive_sum,drive_mul,drive_C,drive_Xpow,zero_add,
    _root_.map_sum,_root_.map_mul,_root_.map_pow (aeval z),aeval_X,aeval_C]
  rfl

theorem trace_eq {P : ℤ[X]} {Q : ℂ[X]} {z : ℂ} (h : (X-C z) * Q = P.map toC)
    (g : ℕ → ℤ) : aeval z (tracePoly P g) = drive Q (intSeq g) 0 := by
  have he : aeval z P = 0 := by
    change eval₂ toC z P = 0
    rw [← eval_map,← h,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul]
  have hq : synthetic P z = Q := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero z)
    rw [synthetic_mul,he,_root_.map_zero,sub_zero,h]
  rw [← synthetic_apply,hq]

end
end Arithmetic
