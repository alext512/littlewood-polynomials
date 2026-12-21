import Margin.Loss

noncomputable section

open Finset

namespace Margin

variable {n b N : ℕ} {u w h : ℕ → ℝ}

/-- The sign of w*h is unrestricted. The cost term absorbs its negative part. -/
theorem pointwise {x t a y : ℝ} (hx : 0 < x) (xu : x ≤ 1) (ht : 0 ≤ t)
    (tx : t ≤ x) (hy : |y| ≤ 1) :
    t * |a| ≤ t * (y*a/x) + (|a| - y*a) := by
  have hc : 0 ≤ |a| - y*a := sub_nonneg.mpr (by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hy)
  rw [← mul_div_assoc]
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ hx
  rw [mul_sub, mul_add, mul_div_cancel₀ _ hx.ne']
  linarith only [mul_nonneg (sub_nonneg.mpr tx) hc,
    mul_nonneg (mul_nonneg ht (abs_nonneg a)) (sub_nonneg.mpr xu)]

/-- Charge the loss only on the unpadded interior, where x is at least rho. -/
theorem inside_estimate (hb : 0 < b) (hu : ∀ i < n, |u i| ≤ 1) (h : ℕ → ℝ) :
    rho (width n b) b * (∑ j ∈ inside n b, |h j|) ≤
      rho (width n b) b * (∑ j ∈ range (width n b),
        pad n b u j * h j / node (width n b) j) +
      innerLoss n b (pad n b u) h := by
  rw [restrict_sum (n := n) (b := b) (f := fun j => pad n b u j * h j /
    node (width n b) j) (by intro j hj; dsimp only; rw [outside hj, zero_mul, zero_div])]
  simp only [innerLoss, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j hj => pointwise (node_pos (width_pos n hb) j)
    (node_le (in_range hj)) (rho_pos (width_pos n hb) hb).le
    (node_inside hj) (pad_bound b hu j)

theorem weighted_total (hN : 0 < N) (w h : ℕ → ℝ) :
    (∑ j ∈ range N, w j * h j / node N j) = (N : ℝ) * weighted N w h := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [weighted, mul_div_cancel₀ _ hp.ne']

/-- Keeping the edge loss separate saves one loss term in (38). -/
theorem weighted_lower (hb : 0 < b) (hu : ∀ i < n, |u i| ≤ 1)
    (hh : Normalized (width n b) h) :
    rho (width n b) b - loss (width n b) (pad n b u) h ≤
      rho (width n b) b * weighted (width n b) (pad n b u) h := by
  have hp : (0 : ℝ) < width n b := by exact_mod_cast width_pos n hb
  have hi := inside_estimate hb hu h
  have ha : (∑ j ∈ inside n b, |h j|) + edgeMass n b h = (width n b : ℝ) :=
    (split_domain n b (fun j => |h j|)).trans hh
  have hl := (split_loss n b u h).trans (total_loss (width_pos n hb) _ _)
  have he := mul_le_of_le_one_left (edge_nonneg n b h) (rho_le n hb)
  rw [weighted_total (width_pos n hb)] at hi
  apply le_of_mul_le_mul_left _ hp
  linarith only [hi, he, hl, congrArg (fun x => rho (width n b) b * x) ha]

theorem eq38 (hb : 0 < b) (hu : ∀ i < n, |u i| ≤ 1)
    (hh : Normalized (width n b) h)
    (hs : loss (width n b) (pad n b u) h < rho (width n b) b / 4) :
    let N := width n b
    let l := loss N (pad n b u) h
    1 / 2 ≤ 1 - l - l / rho N b ∧
    1 - l - l / rho N b ≤ weighted N (pad n b u) h ∧
    3 / 4 < weighted N (pad n b u) h := by
  have hpos := rho_pos (width_pos n hb) hb
  have hrest := rho_le n hb
  have hl := loss_nonneg (width n b) h (pad_bound b hu)
  have hr := weighted_lower hb hu hh
  have hq : loss (width n b) (pad n b u) h / rho (width n b) b < 1 / 4 := by
    rw [div_lt_iff₀ hpos]
    linarith only [hs]
  have hw : 1 - loss (width n b) (pad n b u) h / rho (width n b) b ≤
      weighted (width n b) (pad n b u) h := by
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
    exact hr
  dsimp only
  constructor
  · linarith only [hrest, hq, hs]
  constructor <;> linarith only [hw, hq, hl]

end Margin
