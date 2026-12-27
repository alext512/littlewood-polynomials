import Biased.Taylor

namespace Biased
open Finset

/-! Bounds at the residual angles in the finite test. -/

noncomputable section
open Real
variable {w u : ℝ}

theorem arc_real (h : |w| ≤ 1) (b : variance w * u^2 ≤ 1/32) :
    1/2 ≤ (centered w (π*u)).re := by
  have v := var_nonneg h
  have e : variance w * (π*u)^2 ≤ 16 * (variance w * u^2) := by
    calc
      _ = π^2 * (variance w * u^2) := by ring
      _ ≤ (4:ℝ)^2 * (variance w * u^2) := by
        have f := pi_le_four
        gcongr
      _ = _ := by norm_num
  linarith [(pointwise h (π*u)).1]

theorem arc_imag (h : |w| ≤ 1) (u : ℝ) :
    |(centered w (π*u)).im| ≤ 64 * (variance w * |w| * |u|^3) := by
  have v := var_nonneg h
  refine (pointwise h _).2.trans ?_
  rw [abs_mul,abs_of_pos pi_pos]
  calc
    _ = π^3 * (variance w * |w| * |u|^3) := by ring
    _ ≤ (4:ℝ)^3 * (variance w * |w| * |u|^3) := by
      have f := pi_le_four
      gcongr
    _ = _ := by norm_num

end

end Biased
