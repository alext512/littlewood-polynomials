import LocalXII.Wave

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

def tone (z : ℂ) : ℂ[X] →+* ℂ[X] := eval₂RingHom C (C z * X)

@[simp] theorem tone_C (z u : ℂ) : tone z (C u) = C u := by simp [tone]
@[simp] theorem tone_X (z : ℂ) : tone z X = C z * X := by simp [tone]

theorem tone_coeff (z : ℂ) (Q : ℂ[X]) (i : ℕ) :
    (tone z Q).coeff i = Q.coeff i * z^i := by
  induction Q using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,tone_C,map_pow,tone_X,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp_all

theorem tone_window (z : ℂ) (R : ℕ) :
    tone z⁻¹ (window 1 R) = window z R := by
  unfold window wordPoly
  rw [_root_.map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,tone_C,map_pow,tone_X,mul_pow,← map_pow,← mul_assoc,← map_mul,
      inv_one]
  simp only [one_pow,div_mul_eq_mul_div,one_mul]

theorem tone_boxes (s D : ℕ) (g : ℕ → ℕ) (z : ℂ) :
    tone z⁻¹ (boxes s D g 1) = boxes s D g z := by
  rw [boxes,boxes,_root_.map_prod]
  exact prod_congr rfl fun _ _ => by rw [map_pow,tone_window]

theorem tone_delta (nz : z ≠ 0) (Z : ℕ) :
    tone z⁻¹ (X^Z - 1) = C (z^Z)⁻¹ * (X^Z - C (z^Z)) := by
  rw [map_sub,map_pow,tone_X,map_one,mul_sub,← map_mul,
    inv_mul_cancel₀ (pow_ne_zero _ nz),map_one,mul_pow,← map_pow,inv_pow]

end Compression

end
end LocalXII
