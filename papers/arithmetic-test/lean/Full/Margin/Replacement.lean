import Margin.Shift

noncomputable section

open Finset

namespace Margin

variable {n b N : ℕ} {u : ℕ → ℝ} {p : Column}

/-- Constant replacement for a single column inside the weighted sum. -/
theorem Lower.replace (l : Lower n u p) (hb : 0 < b) :
    let N := width n b
    (∑ j ∈ range N, (pad n b u j : ℂ) * (p.phase^j * p.eval (node N j)) /
      (node N j : ℂ)) =
    ∑ j ∈ range N, (pad n b u j : ℂ) * (p.phase^j * p.eval 0) / (node N j : ℂ) := by
  dsimp only
  rw [← sub_eq_zero, ← sum_sub_distrib]
  refine Eq.trans ?_ (l.tail_zero b)
  refine sum_congr rfl fun j _ => ?_
  have hp : (node (width n b) j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (node_pos (width_pos n hb) j).ne'
  rw [← p.quotient _ hp]
  ring

variable {ι : Type*} [Fintype ι] {P : ι → Column} {h : ℕ → ℝ}

theorem replace_all (hb : 0 < b) (hl : ∀ i, Lower n u (P i))
    (hr : Represents (width n b) P h) :
    let N := width n b
    ((∑ j ∈ range N, pad n b u j * h j / node N j : ℝ) : ℂ) =
      ∑ j ∈ range N, (pad n b u j : ℂ) * frozen P j / (node N j : ℂ) := by
  let N := width n b
  let w := pad n b u
  change ((∑ j ∈ range N, w j * h j / node N j : ℝ) : ℂ) =
    ∑ j ∈ range N, (w j : ℂ) * frozen P j / (node N j : ℂ)
  calc
    _ = ∑ j ∈ range N, ∑ i, (w j : ℂ) *
        ((P i).phase^j * (P i).eval (node N j)) / (node N j : ℂ) := by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Complex.ofReal_div, Complex.ofReal_mul, hr j (mem_range.mp hj)]
      simp only [N, mul_sum, div_eq_mul_inv, sum_mul]
    _ = ∑ j ∈ range N, ∑ i, (w j : ℂ) *
          ((P i).phase^j * (P i).eval 0) / (node N j : ℂ) := by
      rw [sum_comm, sum_comm (s := range N)]
      exact sum_congr rfl fun i _ => (hl i).replace hb
    _ = _ := by simp only [frozen, mul_sum, div_eq_mul_inv, sum_mul]

/-- At x_j = (j+1)/N the factor N cancels the normalizing denominator. -/
theorem reciprocal_node (hN : 0 < N) (j : ℕ) (x : ℂ) :
    x / (node N j : ℂ) / (N : ℂ) = x / ((j : ℂ)+1) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [node, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  rw [div_div, div_mul_cancel₀ _ hn]

theorem weighted_identity (hb : 0 < b) (hl : ∀ i, Lower n u (P i))
    (hr : Represents (width n b) P h) :
    (weighted (width n b) (pad n b u) h : ℂ) =
      ∑ j ∈ range (width n b), (pad n b u j : ℂ) * frozen P j / ((j : ℂ)+1) := by
  rw [weighted, Complex.ofReal_div, replace_all hb hl hr, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun j _ => by
    simpa only [div_eq_mul_inv] using
      reciprocal_node (width_pos n hb) j ((pad n b u j : ℂ) * frozen P j)

end Margin
