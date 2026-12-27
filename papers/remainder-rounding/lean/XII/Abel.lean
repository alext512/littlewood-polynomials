import XII.Quad
import XII.Cycles

/-! Finite Abel summation for a periodic sequence of mean zero on the published grid. -/
namespace XII.Frame
open Finset Filter Polynomial Arithmetic
open Arithmetic.Legendre
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {f : ℕ → ℂ} {n t D i j : ℕ} {V : ℝ}

theorem finite_abel (a b : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range n, a i * b i) =
    (∑ i ∈ range n, a i) * b n +
      ∑ i ∈ range n, (∑ j ∈ range (i+1), a j) * (b i - b (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ (fun i =>
      (∑ j ∈ range (i+1), a j) * (b i - b (i+1))),Finset.sum_range_succ]
    ring

theorem prefix_norm (ht : 0 < t) (hf : Function.Periodic f t) (hv : 0 ≤ V)
    (hu : ∀ i, ‖f i‖ ≤ V) (hz : ∑ i ∈ range t, f i = 0) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ ≤ t*V := by
  rw [cycle_prefix hf hz]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ V fun i _ => hu i).trans ?_)
  rw [card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n ht).le) hv

theorem weighted_sum (hn : 0 < n) (ht : 0 < t) (hf : Function.Periodic f t)
    (hv : 0 ≤ V) (hu : ∀ i, ‖f i‖ ≤ V) (hz : ∑ i ∈ range t, f i = 0)
    (hi : i ≤ D) (hj : j ≤ D) :
    ‖∑ x ∈ range n, f x * (factor i j (point n x):ℂ)‖ ≤
      2*t*V*quadBound D := by
  let b := fun x => (factor i j (point n x):ℂ)
  have he (m : ℕ) := prefix_norm ht hf hv hu hz m
  have hh : ‖b n‖ ≤ quadBound D := by
    unfold b
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact factor_sup hi hj (point_mem hn le_rfl)
  have hq : 0 ≤ quadBound D := by unfold quadBound; positivity
  have hb (x : ℕ) (hx : x < n) : ‖b x - b (x+1)‖ ≤ quadBound D / n := by
    rw [norm_sub_rev]
    unfold b
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact node_change (factor_lip hi hj) hx
  rw [finite_abel f b]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(∑ x ∈ range n, f x)*b n‖ ≤ t*V*quadBound D := by
    rw [norm_mul]
    exact mul_le_mul (he _) hh (norm_nonneg _) (by positivity)
  have h2 : ‖∑ x ∈ range n, (∑ j ∈ range (x+1), f j)*(b x-b (x+1))‖ ≤
      t*V*quadBound D := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (t*V*(quadBound D/n)) fun x hx => ?_).trans_eq ?_
    · rw [norm_mul]
      exact mul_le_mul (he _) (hb x (mem_range.mp hx)) (norm_nonneg _) (by positivity)
    rw [card_range,nsmul_eq_mul]
    field_simp
  exact (add_le_add h1 h2).trans_eq (by ring)

end
end XII.Frame
