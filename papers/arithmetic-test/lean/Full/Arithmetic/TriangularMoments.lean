import Arithmetic.GramSolve

/-! The Legendre data and all the polynomial power moments have
the same kernel. The coefficient on the diagonal is nonzero. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

def colSum (n r : ℕ) (u : ℕ → ℂ) (z : ℂ) :=
  (∑ t ∈ range n, u t * column n 0 z r t) / n

variable {m n k b r : ℕ} {u : ℕ → ℂ} {z : ℂ} {P : ℂ[X]}

theorem col_expand (n r : ℕ) (u : ℕ → ℂ) (z : ℂ) :
    colSum n r u z =
      (∑ i ∈ range (r+1), ((L r).coeff i:ℂ) * pair (wordPoly ℂ n u) z i /
        (n:ℂ)^i) / n := by
  rw [colSum]
  congr 1
  simp only [column,point,add_zero,eval_eq_sum_range,L_degree,Complex.ofReal_sum,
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

theorem measure_iff (hs : Roster m k (extra m k)) (hn : 0 < n) :
    measure (m := m) (k := k) n 0 u = 0 ↔
      (strongPoly m k).map toC ∣ wordPoly ℂ n u := by
  rw [strongPoly,← Grid.product_top hs,Grid.wave_dvd hs]
  simp only [Grid.wave_dot]
  constructor
  · intro h i
    exact (col_iff (u := u) (z := root i) (b := Grid.depth m k (k+1) i.1.val) hn).mp
      (fun j hj => congrFun h ⟨i.1,⟨j,hj⟩,i.2.2⟩) _ i.2.1.isLt
  · intro h
    funext i
    exact (col_iff (u := u) (z := root i) (b := Grid.depth m k (k+1) i.1.val) hn).mpr
      (fun j hj => h ⟨i.1,⟨j,hj⟩,i.2.2⟩) _ i.2.1.isLt

end
end Arithmetic.Legendre
