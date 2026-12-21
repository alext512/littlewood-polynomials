import Margin.Count
import Margin.Clip

noncomputable section

open Finset

namespace Margin

variable {X L W : ℕ} {T : ℝ} {outer inner : ℕ → Prop} {s : Finset ℕ}
    {x a u v : ℝ}

/-- Divide by a finite lower estimate for L without taking logarithms of a count. -/
theorem remove_divisor {Y l c e : ℝ} (hy : 0 < Y) (hc : 0 ≤ c)
    (hl : Y ^ (x-u) ≤ l) (h : l*c ≤ 4 * Y ^ (e+v)) :
    c ≤ 4 * Y ^ (e-x+u+v) := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hy (x-u))
  calc
    _ ≤ l*c := mul_le_mul_of_nonneg_right hl hc
    _ ≤ 4 * Y ^ (e+v) := h
    _ = _ := by
      rw [mul_left_comm (Y ^ (x-u)) 4 _, ← Real.rpow_add hy]
      rw [show x-u+(e-x+u+v) = e+v by ring]

/-- Supply finite bounds for W, T and L on a single block. The error v can
include the extra 2 epsilon in the padding threshold. -/
theorem rate_bound (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s)
    (hv : 0 ≤ v) (hl : (X : ℝ) ^ (x-u) ≤ (L : ℝ))
    (hw : (W : ℝ) ≤ (X : ℝ) ^ (x/a+v)) (ht : T ≤ (X : ℝ) ^ (a+v)) :
    (s.card : ℝ) ≤ 4 * (X : ℝ) ^ (rate x a+u+v) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from h.positive)
  have hy : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx
  have hc : (0 : ℝ) ≤ s.card := by positivity
  unfold rate
  rcases le_total (top x a - x) (1-x) with htop | h1
  · rw [min_eq_left htop]
    apply remove_divisor hy hc hl
    have e1 : (W : ℝ) ≤ (X : ℝ) ^ (top x a+v) := hw.trans
      (Real.rpow_le_rpow_of_exponent_le hx (add_le_add (le_max_left _ _) (le_refl v)))
    have e2 : T ≤ (X : ℝ) ^ (top x a+v) := ht.trans
      (Real.rpow_le_rpow_of_exponent_le hx (add_le_add (le_max_right _ _) (le_refl v)))
    linarith only [e1, e2, h.period_bound hs]
  · rw [min_eq_right h1]
    apply remove_divisor hy hc hl
    have he : (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ)+v) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hx (le_add_of_nonneg_right hv : (1 : ℝ) ≤ 1+v))
    have hm : (L : ℝ) * (s.card : ℝ) ≤ 2 * (X : ℝ) := by
      exact_mod_cast h.divisor_bound hs
    linarith only [hm, he, hy]

theorem finite_quarter (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s)
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hl : (X : ℝ) ^ (x-u) ≤ (L : ℝ))
    (hw : (W : ℝ) ≤ (X : ℝ) ^ (x/clip x+v)) (ht : T ≤ (X : ℝ) ^ (clip x+v)) :
    (s.card : ℝ) ≤ 4 * (X : ℝ) ^ ((1 : ℝ)/4+u+v) := by
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X from h.positive)
  refine (rate_bound h hs hv hl hw ht).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith only [rate_quarter hx])

end Margin
