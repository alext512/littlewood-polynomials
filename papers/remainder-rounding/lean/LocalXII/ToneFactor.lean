import LocalXII.ToneD

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Compression
open scoped Classical
variable {n d s t i h j u Z R D : ℕ} {g : ℕ → ℕ} {z : ℂ}

def bar (R : ℕ) := wordPoly ℝ R (fun _ => 1/(R:ℝ))
def core (s D : ℕ) (g : ℕ → ℕ) := ∏ t ∈ Icc 1 D, bar (s*t) ^ g t

def kernel (s D j Z R : ℕ) (g : ℕ → ℕ) :=
  (X^Z-1)^j * core s D g * bar R

theorem bar_map (R : ℕ) : (bar R).map rC = window 1 R := by
  rw [bar,window,word_map]
  simp [rC]

theorem core_map (s D : ℕ) (g : ℕ → ℕ) : (core s D g).map rC = boxes s D g 1 := by
  rw [core,boxes,Polynomial.map_prod]
  exact prod_congr rfl fun _ _ => by rw [Polynomial.map_pow,bar_map]

theorem factor_wave (nz : z ≠ 0) (s D j Z R : ℕ) (g : ℕ → ℕ) (Q : ℂ[X]) :
    wave s D j Z g Q z * window z R =
      C (jet z j Q * (z/Z)^j) * tone z⁻¹ ((kernel s D j Z R g).map rC) := by
  rw [wave,kernel,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_pow,map_X,Polynomial.map_one,bar_map,core_map,_root_.map_mul (tone z⁻¹),_root_.map_mul (tone z⁻¹),
    tone_boxes,tone_window,_root_.map_pow (tone z⁻¹),tone_delta nz,mul_pow (C (z^Z)⁻¹),← _root_.map_pow C ((z^Z)⁻¹)]
  have e : scaler z Z ^ j = (z/Z)^j * ((z^Z)⁻¹)^j := by
    rw [← mul_pow,scaler,div_mul_eq_div_div,div_eq_mul_inv]
  rw [e,_root_.map_mul,_root_.map_mul,_root_.map_mul]
  ring

theorem coefficient_wave (nz : z ≠ 0) (s D j Z R : ℕ) (g : ℕ → ℕ) (Q : ℂ[X]) (i : ℕ) :
    (wave s D j Z g Q z * window z R).coeff i =
      jet z j Q * (z/Z)^j * (z⁻¹)^i * ((kernel s D j Z R g).coeff i:ℂ) := by
  rw [factor_wave nz,coeff_C_mul,tone_coeff,coeff_map]
  change jet _ _ _ * _ * ((_ : ℝ) * (_ : ℂ)) = _
  ring

end Compression

end
end LocalXII
