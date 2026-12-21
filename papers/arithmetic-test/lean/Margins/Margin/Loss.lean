import Margin.Grid

noncomputable section

open Finset

namespace Margin

variable {n b N : ℕ} {u w h : ℕ → ℝ}

def leftMass (b : ℕ) (h : ℕ → ℝ) : ℝ := ∑ j ∈ range b, |h j|

def edgeMass (n b : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ (range (width n b)).filter (fun j => j ∉ inside n b), |h j|

def innerLoss (n b : ℕ) (w h : ℕ → ℝ) : ℝ := ∑ j ∈ inside n b, cost w h j

theorem cost_nonneg (h : ℕ → ℝ) {j : ℕ} (hw : |w j| ≤ 1) : 0 ≤ cost w h j := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hw

theorem loss_nonneg (N : ℕ) (h : ℕ → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    0 ≤ loss N w h := div_nonneg
      (sum_nonneg fun j _ => cost_nonneg h (hw j)) (Nat.cast_nonneg _)

theorem split_domain (n b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ inside n b, f j) +
      (∑ j ∈ (range (width n b)).filter (fun j => j ∉ inside n b), f j)
      = ∑ j ∈ range (width n b), f j := by
  have he : (range (width n b)).filter (fun j => j ∈ inside n b) = inside n b := by
    ext j
    rw [mem_filter]
    exact ⟨And.right, fun hj => ⟨in_range hj, hj⟩⟩
  have h := sum_filter_add_sum_filter_not (range (width n b)) (fun j => j ∈ inside n b) f
  rw [he] at h
  exact h

theorem split_loss (n b : ℕ) (u h : ℕ → ℝ) :
    innerLoss n b (pad n b u) h + edgeMass n b h =
      ∑ j ∈ range (width n b), cost (pad n b u) h j := by
  rw [← split_domain, innerLoss, edgeMass]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [cost, outside (mem_filter.mp hj).2, zero_mul, sub_zero]

theorem edge_nonneg (n b : ℕ) (h : ℕ → ℝ) : 0 ≤ edgeMass n b h :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem left_le_edges (n b : ℕ) (h : ℕ → ℝ) : leftMass b h ≤ edgeMass n b h := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => abs_nonneg (h j))
  intro j hj
  have lt := mem_range.mp hj
  exact mem_filter.mpr ⟨mem_range.mpr (by unfold width; omega),
    fun hi => (not_le_of_gt lt) (mem_Ico.mp hi).1⟩

theorem total_loss (hN : 0 < N) (w h : ℕ → ℝ) :
    ∑ j ∈ range N, cost w h j = (N : ℝ) * loss N w h := by
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [loss, mul_div_cancel₀ _ pos.ne']

/-- The first b sites alone are charged within the total loss. -/
theorem left_budget (h : ℕ → ℝ) (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1) :
    leftMass b h ≤ (width n b : ℝ) * loss (width n b) (pad n b u) h := by
  rw [← total_loss (width_pos n hb), ← split_loss]
  exact (left_le_edges n b h).trans (le_add_of_nonneg_left
    (sum_nonneg fun i _ => cost_nonneg h (pad_bound b hu i)))

theorem inside_mass (hb : 0 < b) (hu : ∀ j < n, |u j| ≤ 1)
    (hh : Normalized (width n b) h) :
    (1 - loss (width n b) (pad n b u) h) * (width n b : ℝ) ≤
      ∑ j ∈ inside n b, |h j| := by
  have ha : (∑ j ∈ inside n b, |h j|) + edgeMass n b h = (width n b : ℝ) :=
    (split_domain n b (fun j => |h j|)).trans hh
  have he := (split_loss n b u h).trans (total_loss (width_pos n hb) _ _)
  have hc : 0 ≤ innerLoss n b (pad n b u) h :=
    sum_nonneg fun i _ => cost_nonneg h (pad_bound b hu i)
  linarith only [ha, he, hc]

end Margin
