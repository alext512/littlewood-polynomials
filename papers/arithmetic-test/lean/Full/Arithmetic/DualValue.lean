import Arithmetic.WordMoments

/-! A dual bound for the alternating sum. The identity only needs
even length at least two. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

def slope (n j : ℕ) := (-1:ℝ)^j + abscissa n j / (n-1:ℝ)
def best (n : ℕ) := (n:ℝ) - n/(n-1:ℝ)

variable {n j : ℕ} {w : ℕ → ℝ} {c : ℝ}

theorem even_linear (he : Even n) (m : ℕ) :
    ∑ j ∈ range n, (-1:ℝ)^j * abscissa m j = -(n:ℝ) := by
  obtain ⟨q,rfl⟩ := he
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show q.succ+q.succ = q+q+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      ih,pow_succ,(show Even (q+q) from ⟨q,rfl⟩).neg_one_pow]
    simp only [abscissa,Nat.cast_add,Nat.cast_one]
    ring

theorem denom (hn : 2 ≤ n) : 0 < (n:ℝ)-1 := by
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem x_bound (hj : j < n) :
    -(n-1:ℝ) ≤ abscissa n j ∧ abscissa n j ≤ (n-1:ℝ) := by
  have : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  unfold abscissa
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem slope_abs (hn : 2 ≤ n) (hj : j < n) :
    |slope n j| = 1 + ((-1:ℝ)^j * abscissa n j)/(n-1:ℝ) := by
  obtain ⟨hl,hu⟩ := x_bound hj
  unfold slope
  rcases neg_one_pow_eq_or ℝ j with h|h
  · have hh : -1 ≤ abscissa n j/(n-1:ℝ) := (le_div_iff₀ (denom hn)).mpr (by linarith)
    rw [h,one_mul,abs_of_nonneg (by linarith)]
  · have hh : abscissa n j/(n-1:ℝ) ≤ 1 := (div_le_iff₀ (denom hn)).mpr (by linarith)
    rw [h,abs_of_nonpos (by linarith)]
    ring

theorem slope_sum (hn : 2 ≤ n) (he : Even n) :
    ∑ j ∈ range n, |slope n j| = (n:ℝ) - n/(n-1:ℝ) := by
  rw [sum_congr rfl (fun j hj => slope_abs hn (mem_range.mp hj)),sum_add_distrib,← sum_div,
    even_linear he,sum_const,card_range,nsmul_one,neg_div,← sub_eq_add_neg]

theorem adjust_alt (h : low n w) : alt n w = ∑ j ∈ range n, w j * slope n j := by
  have h1 := ((centered_iff n w).mp h).2.1
  simp only [slope,mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,h1,zero_div,add_zero,alt]

theorem dual_bound (hn : 2 ≤ n) (he : Even n) (h : low n w)
    (hw : ∀ j < n, |w j| ≤ c) : |alt n w| ≤ c*best n := by
  rw [adjust_alt h,best,← slope_sum hn he,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw _ (mem_range.mp hj)) (abs_nonneg _)

end
end Arithmetic.Examples
