import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

open Finset

namespace Margin

/-- The two padding intervals both have length b. -/
def width (n b : ℕ) := n + 2*b

def inside (n b : ℕ) := Ico b (b+n)

def pad (n b : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ∈ inside n b then u (j-b) else 0

def node (N j : ℕ) : ℝ := ((j : ℝ)+1) / N
def rho (N b : ℕ) : ℝ := (b : ℝ) / N

def cost (w h : ℕ → ℝ) (j : ℕ) := |h j| - w j * h j
def loss (N : ℕ) (w h : ℕ → ℝ) := (∑ j ∈ range N, cost w h j) / (N : ℝ)
def weighted (N : ℕ) (w h : ℕ → ℝ) :=
  (∑ j ∈ range N, w j * h j / node N j) / (N : ℝ)

def Normalized (N : ℕ) (h : ℕ → ℝ) : Prop := ∑ j ∈ range N, |h j| = (N : ℝ)

variable {n b N j : ℕ} {u : ℕ → ℝ}

theorem width_pos (n : ℕ) (hb : 0 < b) : 0 < width n b := by
  unfold width
  omega

theorem in_range {n b : ℕ} : inside n b ⊆ range (width n b) := by
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  rw [mem_range, width]
  omega

theorem inside_shift (b : ℕ) (hj : j < n) :
    pad n b u (b+j) = u j := by
  have hm : b+j ∈ inside n b := mem_Ico.mpr ⟨by omega, by omega⟩
  simp [pad, hm]

theorem outside (hj : j ∉ inside n b) : pad n b u j = 0 := if_neg hj

theorem empty_left (n : ℕ) (hj : j < b) : pad n b u j = 0 :=
  outside fun h => (not_le_of_gt hj) (mem_Ico.mp h).1

theorem pad_bound (b : ℕ) (hu : ∀ i < n, |u i| ≤ 1) (j : ℕ) :
    |pad n b u j| ≤ 1 := by
  by_cases hj : j ∈ inside n b
  · rw [pad, if_pos hj]
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    exact hu _ (by omega)
  rw [outside hj, abs_zero]
  norm_num

theorem restrict_sum {α : Type*} [AddCommMonoid α] {f : ℕ → α}
    (h : ∀ i, i ∉ inside n b → f i = 0) :
    (∑ i ∈ range (width n b), f i) = ∑ i ∈ inside n b, f i :=
  (sum_subset in_range (fun i _ hi => h i hi)).symm

theorem reindex {α : Type*} [AddCommMonoid α] (n b : ℕ) (f : ℕ → α) :
    (∑ i ∈ inside n b, f i) = ∑ j ∈ range n, f (b+j) := by
  rw [inside, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem node_pos (hN : 0 < N) (j : ℕ) : 0 < node N j := by
  unfold node
  positivity

theorem node_le (hj : j ∈ range N) : node N j ≤ 1 := by
  have lt := mem_range.mp hj
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [node, div_le_iff₀ hp, one_mul]
  exact_mod_cast (show j+1 ≤ N from lt)

theorem rho_pos (hN : 0 < N) (hb : 0 < b) : 0 < rho N b := by
  unfold rho
  positivity

theorem rho_le (n : ℕ) (hb : 0 < b) : rho (width n b) b ≤ 1 := by
  have hp : (0 : ℝ) < width n b := by exact_mod_cast width_pos n hb
  rw [rho, div_le_iff₀ hp, one_mul]
  exact_mod_cast (show b ≤ width n b by unfold width; omega)

theorem node_inside (hj : j ∈ inside n b) :
    rho (width n b) b ≤ node (width n b) j := by
  have h := (mem_Ico.mp hj).1
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show b ≤ j + 1 by omega)

end Margin
