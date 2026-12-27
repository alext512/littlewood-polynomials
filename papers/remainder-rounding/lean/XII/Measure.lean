import XII.Quad
import Arithmetic.Oscillating

/-! Paper VI, GramEntries.column and the list-independent portion of TriangularMoments. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

def wave (b o : ℕ) (z : ℂ) (i t : ℕ) :=
  z^t * ((eval (point b (t+o)) (L i):ℝ):ℂ)


def colSum (n r : ℕ) (u : ℕ → ℂ) (z : ℂ) :=
  (∑ t ∈ range n, u t * wave n 0 z r t) / n

variable {m n k b r : ℕ} {u : ℕ → ℂ} {z : ℂ} {P : ℂ[X]}

theorem col_expand (n r : ℕ) (u : ℕ → ℂ) (z : ℂ) :
    colSum n r u z =
      (∑ i ∈ range (r+1), ((L r).coeff i:ℂ) * pair (wordPoly ℂ n u) z i /
        (n:ℂ)^i) / n := by
  rw [colSum]
  congr 1
  simp only [wave,point,add_zero,eval_eq_sum_range,L_degree,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_natCast,
    mul_sum,pair_word,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [div_pow]; ring

theorem col_zero (h : ∀ i ≤ r, pair (wordPoly ℂ n u) z i = 0) : colSum n r u z = 0 := by
  rw [col_expand,sum_eq_zero,zero_div]
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),mul_zero,zero_div]

theorem col_leading (h : ∀ i < r, pair (wordPoly ℂ n u) z i = 0) :
    colSum n r u z =
      ((L r).coeff r:ℂ) * pair (wordPoly ℂ n u) z r / (n:ℂ)^(r+1) := by
  rw [col_expand,Finset.sum_range_succ,sum_eq_zero]
  · rw [zero_add,div_div,pow_succ]
  · intro j hj
    rw [h _ (mem_range.mp hj),mul_zero,zero_div]

theorem col_iff (hn : 0 < n) :
    (∀ i < b, colSum n i u z = 0) ↔ (∀ i < b, pair (wordPoly ℂ n u) z i = 0) := by
  constructor
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have he := h i hi
      have hl := col_leading (u := u) (z := z) (n := n) (r := i)
        (fun j hj => ih j hj (hj.trans hi))
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hi' : ((L i).coeff i:ℂ) ≠ 0 := by exact_mod_cast (L_positive i).ne'
      rw [hl,_root_.div_eq_zero_iff] at he
      exact (mul_eq_zero.mp (he.resolve_right (pow_ne_zero _ hn'))).resolve_left hi'
  · intro h i hi
    exact col_zero fun j hj => h j (hj.trans_lt hi)

end
end XII.Frame
