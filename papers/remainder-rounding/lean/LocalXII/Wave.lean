import LocalXII.Boxes
import LocalXII.Jets

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

variable {s D j Z R : ℕ} {b g : ℕ → ℕ} {z : ℂ} {B : ℝ} {Q : ℂ[X]}

/-- The root-normalizing scalar for (X^Z-z^Z)^j. -/
def scaler (z : ℂ) (Z : ℕ) := z / ((Z:ℂ)*z^Z)

def wave (s D j Z : ℕ) (g : ℕ → ℕ) (Q : ℂ[X]) (z : ℂ) :=
  C (jet z j Q * scaler z Z ^ j) * ((X^Z - C (z^Z))^j * boxes s D g z)

theorem scaler_norm (hz : ‖z‖ = 1) (Z : ℕ) : ‖scaler z Z‖ = (Z:ℝ)⁻¹ := by
  rw [scaler,norm_div,norm_mul,Complex.norm_natCast,norm_pow,hz,one_pow,mul_one,one_div]

theorem scaler_jet (hz : z ≠ 0) (p : 0 < Z) :
    scaler z Z * eval z (derivative (X^Z - C (z^Z))) = 1 := by
  rw [scaler,_root_.map_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,
    eval_pow,eval_X,div_mul_eq_mul_div,div_eq_one_iff_eq
      (mul_ne_zero (by exact_mod_cast p.ne') (pow_ne_zero _ hz))]
  rw [← mul_assoc,mul_comm z,mul_assoc,← pow_succ',Nat.sub_add_cancel p]

theorem wave_jet (pos : 0 < s) (hz : IsPrimitiveRoot z s) (r : 0 < R)
    (p : 0 < Z) (j D : ℕ) (g : ℕ → ℕ) (Q : ℂ[X]) :
    jet z j (wave s D j Z g Q z * window z R) = jet z j Q := by
  have zero : eval z (X^Z-C (z^Z)) = 0 := by simp
  have ne := hz.ne_zero pos.ne'
  rw [wave,mul_assoc,mul_assoc,jet_C_mul,jet_mul_pow j _ zero,eval_mul,boxes_value pos hz,
    window_at ne r,one_mul,mul_one,mul_assoc,← mul_pow,scaler_jet ne p,one_pow,mul_one]

theorem wave_dvd (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s)
    (le : ∀ i ∈ Icc 1 D, b i ≤ g i) (Z R : ℕ) (Q : ℂ[X]) :
    (layers D b).map toC ∣ wave s D (b s) Z g Q z * window z R := by
  have hd : (X-C z) ∣ X^Z - C (z^Z) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  rw [layers_side hs hz,wave]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (mul_dvd_mul (pow_dvd_pow_of_dvd hd _) (boxes_divide hs hz le)) _) _

theorem wave_out (pos : 0 < s) (hz : IsPrimitiveRoot z s)
    (ht : s ∈ Icc 1 D) {w} (hw : IsPrimitiveRoot w s) (hne : w ≠ z)
    (added : g s = j+1) (Z R : ℕ) (Q : ℂ[X]) :
    jet w j (wave s D j Z g Q z * window z R) = 0 := by
  apply jet_flat
  rw [← added,wave]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (boxes_zero pos hz ht hw hne g) _) _) _

theorem wave_control (hs : s ∈ Icc 1 D) (hz : IsPrimitiveRoot z s)
    (count : ∑ i ∈ Icc 1 D, g i ≤ D)
    (size : ‖jet z j Q‖ ≤ B) (Z : ℕ) :
    Controlled (wave s D j Z g Q z) (j*Z + D^3) (B * (2/(Z:ℝ))^j) := by
  have unit := primitive_norm (mem_Icc.mp hs).1 hz
  have norm : ‖z^Z‖ = 1 := by rw [norm_pow,unit,one_pow]
  have h := (Controlled.constant (jet z j Q * scaler z Z ^ j)).mul
    (((controlled_diff norm Z).pow j).mul (boxes_control hs hz count))
  rw [zero_add,mul_one,norm_mul,norm_pow,scaler_norm unit] at h
  refine h.mono le_rfl ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right size (by positivity)) (by positivity)).trans ?_)
  rw [mul_assoc,← mul_pow,mul_comm (Z:ℝ)⁻¹,← div_eq_mul_inv]

end
end LocalXII
