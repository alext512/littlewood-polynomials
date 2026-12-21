import Margin.Columns

noncomputable section

open Finset

namespace Margin

variable {p : Column} {n b r : ℕ} {u : ℕ → ℝ}

/-- The shift by c is arbitrary and does not increase the required degrees. -/
theorem Lower.translated (l : Lower n u p) (hr : r < p.degree) (c : ℂ) :
    (∑ j ∈ range n, (u j : ℂ) * p.phase^j * ((j : ℂ)+c)^r) = 0 := by
  calc
    _ = ∑ j ∈ range n, ∑ k ∈ range (r+1),
        (u j : ℂ) * p.phase^j * (j : ℂ)^k * (c^(r-k) * (r.choose k : ℂ)) := by
      refine sum_congr rfl fun j _ => ?_
      rw [add_pow, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun k hk => ?_
      have hk' : k < p.degree := by have := mem_range.mp hk; omega
      rw [← sum_mul, l k hk', zero_mul]

theorem Lower.original_nodes (l : Lower n u p) (hr : r < p.degree) (b N : ℕ) :
    (∑ j ∈ range n, (u j : ℂ) * p.phase^(b+j) * (node N (b+j) : ℂ)^r) = 0 := by
  calc
    _ = (∑ j ∈ range n, (u j : ℂ) * p.phase^j * ((j : ℂ) + ((b : ℂ)+1))^r) *
        (p.phase^b / (N : ℂ)^r) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [node, Nat.cast_add, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_natCast, pow_add, div_pow]
      rw [show (b : ℂ) + (j : ℂ) + 1 = (j : ℂ) + ((b : ℂ) + 1) by ring]
      ring
    _ = 0 := by rw [l.translated hr, zero_mul]

/-- Every required lower power vanishes on the padded grid, including its phase shift. -/
theorem Lower.padded (l : Lower n u p) (hr : r < p.degree) (b : ℕ) :
    (∑ j ∈ range (width n b),
      (pad n b u j : ℂ) * p.phase^j * (node (width n b) j : ℂ)^r) = 0 := by
  rw [restrict_sum (n := n) (b := b) (by
    intro i hi
    rw [outside hi, Complex.ofReal_zero, zero_mul, zero_mul]), reindex]
  refine Eq.trans ?_ (l.original_nodes hr b (width n b))
  exact sum_congr rfl fun j hj => by rw [inside_shift b (mem_range.mp hj)]

theorem Lower.tail_zero (l : Lower n u p) (b : ℕ) :
    (∑ j ∈ range (width n b),
      (pad n b u j : ℂ) * p.phase^j * p.tail (node (width n b) j)) = 0 := by
  simp only [Column.tail, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  calc
    _ = (∑ j ∈ range (width n b), (pad n b u j : ℂ) * p.phase^j *
        (node (width n b) j : ℂ)^r) * p.coeff (r+1) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [l.padded (mem_range.mp hr), zero_mul]

end Margin
