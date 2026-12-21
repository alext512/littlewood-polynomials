import Sw.SharpArc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem angle_factor {z : ℂ} (e : 19/20 ≤ z.re) :
    |z.arg| ≤ 9/5*|z.im| := by
  have p := pi_pos
  have b : 0 ≤ z.re := by linarith
  have l : 19/20 ≤ ‖z‖ := e.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
  have g : 0 < ‖z‖ := by linarith
  have h : |z.arg/π| ≤ 1/2 := by
    rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr b]
  have y := sine_lower h
  rw [mul_div_cancel₀ _ p.ne',Complex.sin_arg,abs_div,abs_of_pos p,
    abs_div,abs_of_pos g,←mul_div_assoc,div_le_div_iff₀ p g] at y
  linarith only [y,mul_le_mul_of_nonneg_left l (abs_nonneg z.arg),
    mul_le_mul_of_nonneg_left pi_short (abs_nonneg z.im),abs_nonneg z.im]

theorem cubic_point {s t : ℝ} (hs : |s| ≤ 1) (u : |t| < exp (-21000)) :
    let z := Biased.centered s (π*t)
    3/4 ≤ z.re ∧ |z.im| ≤ 60*(prob s*(1-prob s)*|t|^3) ∧
      |z.arg| ≤ 80*exp (-21000)*(prob s*(1-prob s)*t^2) := by
  have rr := re_point hs u
  have e : 0 ≤ prob s*(1-prob s) := by
    rw [show prob s*(1-prob s) = variance s / 4 by unfold prob variance; ring]
    exact div_nonneg (var_nonneg hs) (by norm_num)
  have z := im_point hs t
  have l : 0 ≤ prob s*(1-prob s)*|t|^3 := by positivity
  have g := angle_factor rr
  have m := mul_le_mul_of_nonneg_left u.le (show 0 ≤ prob s*(1-prob s)*t^2 by positivity)
  have a : |t|^3 = t^2*|t| := by rw [←sq_abs t]; ring
  rw [a] at z l
  exact ⟨by linarith only [rr],by rw [a]; linarith only [z,l],by linarith only [z,g,l,m]⟩

end Coins
end Criteria

end
end Shortest.Frequency
