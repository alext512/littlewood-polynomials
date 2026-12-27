import F167.Stride
import F167.Geometry

/-! The actual finite margin gives a stronger tolerance than required by the Fourier test. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D : ℕ} {u : ℕ → ℝ} {g : ℕ → ℤ}

def tol (m : ℕ → ℕ) (n D : ℕ) : ℝ :=
  1 / (1024 * energy (rankB m) n * (D:ℝ)^5 * amplitude m n D)

namespace Guard
variable (h : Guard m n D)
include h

theorem tol_pos : 0 < tol m n D := by
  have := h.dp
  have := h.E_pos
  have := one_amp m n D
  unfold tol
  positivity

theorem low : tol m n D ≤ 1 / (512 * energy (rankB m) n) := by
  have := h.E_pos
  unfold tol
  apply one_div_le_one_div_of_le (by positivity)
  have he : 512 * energy (rankB m) n ≤ 1024 * energy (rankB m) n := by linarith
  exact he.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.dr)).trans
    (le_mul_of_one_le_right (by positivity) (one_amp _ _ _)))

theorem half : tol m n D ≤ 1/2 :=
  h.low.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [h.E_one]))

theorem slack : ((D:ℝ)+1) * tol m n D < 1 := by
  have := h.E_one
  have := h.dp
  have := one_amp m n D
  rw [tol,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
  have hw : (D:ℝ) ≤ (D:ℝ)^5 := le_self_pow₀ h.dr (by decide)
  have ha := mul_le_mul (show 1024 ≤ 1024 * energy (rankB m) n by linarith [h.E_one])
    hw (by positivity) (by positivity)
  exact lt_of_lt_of_le (show (D:ℝ)+1 < 1024*D by linarith [h.dr])
    (ha.trans (le_mul_of_one_le_right (by positivity) (one_amp _ _ _)))

theorem absorbed : tol m n D * amplitude m n D * (D:ℝ)^5 < 1 := by
  have he := h.E_one
  have hd := h.dp
  have ha := one_amp m n D
  rw [tol,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  have hh : 1 < 1024 * energy (rankB m) n := by linarith
  linarith only [mul_lt_mul_of_pos_right hh
    (show (0:ℝ) < (D:ℝ)^5 * amplitude m n D by positivity)]

theorem scale :
    n * delta m n D * tol m n D ^ 2 = 4096 * (D:ℝ)^3 * energy (rankB m) n := by
  have := h.E_pos
  have := h.dp
  have := one_amp m n D
  rw [h.delta_mul,tol]
  field_simp
  ring

theorem stride_energy
    (he : (∑ i ∈ range n, (u i)^2) ≤ 2 * (energy (rankB m) n / delta m n D)) :
    (D:ℝ)^2 * (∑ i ∈ range n, (u i)^2) < stride n D * tol m n D ^ 2 := by
  have ht := h.stride_lower (j:=D) le_rfl
  rw [max_eq_right h.dp] at ht
  have hv : (n:ℝ) ≤ 3 * D * (stride n D:ℝ) := by exact_mod_cast ht
  have hh := mul_le_mul_of_nonneg_right hv
    (mul_nonneg h.delta_pos.le (sq_nonneg (tol m n D)))
  have hp := h.dp
  have hδ := h.delta_pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (sq_nonneg (D:ℝ)))
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hδ]
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 3*D by positivity)
  have hx : (0:ℝ) < (D:ℝ)^3 * energy (rankB m) n := by have := h.E_pos; positivity
  linarith only [hh,h.scale,hx]

theorem extension
    (hr : Recurs n ((base m).map toReal) (u - Symmetry.liftZ g))
    (near : ∀ i < n, |u i| ≤ 1/2)
    (he : (∑ i ∈ range n, (u i)^2) ≤ 2 * (energy (rankB m) n / delta m n D)) :
    (∀ i < n, |u i| ≤ tol m n D) ∧
      ∃ (G : ℕ → ℤ) (f : ℕ → ℕ), (∀ i < n, G i = g i) ∧ Chain D m f G := by
  obtain ⟨L,hl,hc⟩ := h.short
  have hs := uniform hl hc hr h.monic h.reciprocal near (stride_upper n D)
    h.tol_pos h.half (h.stride_energy he)
  obtain ⟨G,heq,hg,hb⟩ := hl.prolong hr hs h.tol_pos.le h.slack h.grid
  exact ⟨hs,G,_,heq,(hl.limited hg hb).chain fun _ hi => h.mult_le hi⟩

end Guard

end
end F167
