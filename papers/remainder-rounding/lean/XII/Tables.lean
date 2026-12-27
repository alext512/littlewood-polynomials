import XII.Reduction

/-! The two endpoint tables reconstruct the lattice center. Only short sums remain. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k i d j : ℕ} {R : ℤ[X]} {c : ℝ} {r : Bool}

theorem ones_at (d i : ℕ) : (ones ℤ d).coeff i = if i < d then 1 else 0 := by
  by_cases hi : i < d
  · rw [← word_const,word_coeff _ hi,if_pos hi]
  rw [if_neg hi]
  by_cases hd : d = 0
  · simp [hd,ones]
  rw [← word_const]
  exact coeff_eq_zero_of_natDegree_lt ((word_degree _ _).trans_lt (by omega))

theorem center_formula (he : Even n) (k : ℕ) (r : Bool) :
    center n k r =
    ones ℤ (independent n r) + C ((-1:ℤ)^k) * (ones ℤ n - ones ℤ (independent n r)) := by
  cases r
  · simp [center,independent,fold]
  rw [center,fold,if_pos rfl]
  congr 1
  ext i
  rw [Nat.even_iff] at he
  rw [turn_coeff,coeff_C_mul,coeff_sub,ones_at,ones_at,ones_at,independent,
    if_pos rfl]
  simp only [revAt,Function.Embedding.coeFn_mk]
  by_cases hi : i ≤ n-1
  · simp only [if_pos hi]
    by_cases hj : i < n/2
    · rw [if_neg (by omega : ¬ n-1-i < n/2),if_pos (by omega : i < n),if_pos hj,sub_self]
    by_cases hu : i < n
    · rw [if_pos (by omega : n-1-i < n/2),if_pos hu,if_neg hj,sub_zero]
    rw [if_neg (by omega : ¬ n-1-i < n/2),if_neg hu,if_neg hj,sub_zero]
  simp only [if_neg hi,if_neg (by omega : ¬ i < n/2),if_neg (by omega : ¬ i < n),sub_zero]

def tab (n k j : ℕ) := powerSum (modulus n k) (Nat.clog 2 (n+1)) j

theorem Range.center_binary (h : Range n k) (he : Even n) (r : Bool) (i : ℕ) :
    (center n k r %ₘ modulus n k).coeff i =
      (tab n k (independent n r)).2.coeff i +
      (-1:ℤ)^k*((tab n k n).2.coeff i - (tab n k (independent n r)).2.coeff i) := by
  unfold tab
  rw [binary_power h.monic (independent_le n r),binary_power h.monic le_rfl,
    center_formula he,add_modByMonic,C_mul',smul_modByMonic,smul_eq_C_mul,sub_modByMonic,
    coeff_add,coeff_C_mul,coeff_sub]
  rfl

theorem Range.column_binary (h : Range n k) (hj : j ≤ n) (r : Bool) (i : ℕ) :
    column n k r j i = (tab n k j).1.coeff i +
      if r then (-1:ℤ)^k * (tab n k (n-1-j)).1.coeff i else 0 := by
  unfold tab
  rw [binary_power h.monic hj,binary_power h.monic (by omega : n-1-j ≤ n)]
  rfl

theorem truncated_turn (hv : R.natDegree < d) (hd : d ≤ n) (k i : ℕ) (P : ℤ[X]) :
    ((turn k (n-1) R) %ₘ P).coeff i =
    ∑ j ∈ range d, R.coeff j * ((-1:ℤ)^k * coord P (n-1-j) i) := by
  rw [turn_sum (hv.trans_le hd)]
  exact (sum_subset (range_mono hd) fun j _ hj => by
    rw [coeff_eq_zero_of_natDegree_lt (hv.trans_le (le_of_not_gt (mt mem_range.mpr hj))),
      zero_mul]).symm

end
end XII
