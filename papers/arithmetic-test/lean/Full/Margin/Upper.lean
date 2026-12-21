import Margin.Harmonic
import Margin.Replacement
import Margin.Interior

noncomputable section

open Finset

namespace Margin

variable {ι : Type*} [Fintype ι] {P : ι → Column} {n b N : ℕ} {u w h : ℕ → ℝ}

theorem summand_le (P : ι → Column) {y : ℝ} (hy : |y| ≤ 1) (j : ℕ) :
    ‖(y : ℂ) * frozen P j / ((j : ℂ) + 1)‖ ≤ 1 / ((j : ℝ) + 1) * constants P := by
  have eq : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
    have e : (j : ℂ)+1 = (((j : ℝ)+1 : ℝ) : ℂ) := by simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, eq, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _) hy).trans
    (frozen_le P j)) (by positivity)

theorem harmonic_control (hw : ∀ j, |w j| ≤ 1) (P : ι → Column) (N : ℕ) :
    ‖∑ j ∈ range N, (w j : ℂ) * frozen P j / ((j : ℂ)+1)‖ ≤
      harmonic N * constants P := by
  apply (norm_sum_le _ _).trans
  rw [harmonic, sum_mul]
  exact sum_le_sum fun j _ => summand_le P (hw j) j

theorem weighted_upper (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (hl : ∀ i, Lower n u (P i)) (hr : Represents (width n b) P h) :
    weighted (width n b) (pad n b u) h ≤ logFactor (width n b) * constants P := by
  have hc := harmonic_control (pad_bound b hu) P (width n b)
  rw [← weighted_identity hb hl hr, Complex.norm_real, Real.norm_eq_abs] at hc
  exact ((le_abs_self _).trans hc).trans
    (mul_le_mul_of_nonneg_right (harmonic_le (width_pos n hb)) (constants_nonneg P))

/-- The displayed (39), together with a strict improvement of its constant. -/
theorem eq39 (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1) (hl : ∀ i, Lower n u (P i))
    (hr : Represents (width n b) P h) (hh : Normalized (width n b) h)
    (hs : loss (width n b) (pad n b u) h < rho (width n b) b / 4) :
    1 / 2 ≤ logFactor (width n b) * constants P ∧
    3 / 4 < logFactor (width n b) * constants P := by
  obtain ⟨hlow, hmid, hsharp⟩ := eq38 hb hu hh hs
  have hhigh := weighted_upper hb hu hl hr
  exact ⟨hlow.trans (hmid.trans hhigh), hsharp.trans_le hhigh⟩

end Margin
