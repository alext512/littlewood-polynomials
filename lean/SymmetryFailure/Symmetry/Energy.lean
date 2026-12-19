import Symmetry.Frame
import Biased.Model

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The close-mode energy implies the uniform square budget. All
logarithms are natural. -/

variable {t s k L Z n : ℕ} {u w : Seq ℝ}

theorem log_cost (h : Frame t s k L Z n) :
    4*((k:ℝ)*Real.log ((n^(k+1):ℕ):ℝ)) ≤ 2^(100*t) := by
  have p := h.positive
  have n0 : (0:ℝ) < n := by exact_mod_cast (by have := h.big; omega : 0 < n)
  have lh : Real.log (n:ℝ) ≤ ((700000*t:ℕ):ℝ) := by
    refine (Real.log_le_log n0 (by exact_mod_cast h.upper :
        (n:ℝ) ≤ 2^(700000*t))).trans ?_
    rw [Real.log_pow]
    have b : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) b
  rw [Nat.cast_pow, Real.log_pow]
  apply le_trans (b := 4*((k:ℝ)*(((k+1:ℕ):ℝ)*((700000*t:ℕ):ℝ))))
  · gcongr
  have c := h.k_size
  have f : 700000*t ≤ 2^(21*t) := linear_budget (d := 20) p (by omega)
  have num : 4*(k*((k+1)*(700000*t))) ≤ 2^(100*t) := by
    refine (Nat.mul_le_mul (by decide : 4 ≤ 2^2)
      (Nat.mul_le_mul (by omega : k ≤ 2^(23*t))
        (Nat.mul_le_mul (by omega : k+1 ≤ 2^(23*t)) f))).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact n_two_le (by omega)
  exact_mod_cast num

theorem square_bound (h : Frame t s k L Z n) (b : Means n s k Z w)
    (e : (∑ i ∈ range n, Biased.variance (w i) * (u i)^2) ≤
      k * Real.log ((n^(k+1):ℕ):ℝ)) :
    (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t) := by
  apply le_trans _ (log_cost h)
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have g : 1 ≤ 4*Biased.variance (w i) := by
    unfold Biased.variance
    have := b.bound i
    nlinarith [sq_abs (w i),abs_nonneg (w i)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) g

theorem tiny_square (p : 0 < t) (w u : ℝ) (s : |u| ≤ tiny t) :
    Biased.variance w * u^2 ≤ 1/32 := by
  have e : tiny t ≤ 1/8 := by
    rw [tiny,← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by simpa only [show (2:ℝ)^3 = 8 by norm_num] using r_two_le (by omega : 3 ≤ 313000*t))
  have g : Biased.variance w ≤ 1 := sub_le_self _ (sq_nonneg _)
  apply le_trans (mul_le_of_le_one_left (sq_nonneg _) g)
  nlinarith [abs_le.mp (s.trans e)]

theorem tiny_cubic (h : Setup t s k L Z n) (b : Means n s k Z w)
    (small : ∀ i < n, |u i| ≤ tiny t)
    (e : (∑ i ∈ range n, u i ^ 2) ≤ 2^(100*t)) :
    (∑ i ∈ range n, Biased.variance (w i) * |w i| * |u i|^3) ≤ 1/512 := by
  have p := h.positive
  calc
    _ ≤ ∑ i ∈ range n, (u i)^2 * tiny t := by
      apply sum_le_sum
      intro i hi
      have g : Biased.variance (w i)*|w i| ≤ 1 := by
        apply le_trans (mul_le_of_le_one_left (abs_nonneg _)
          (show Biased.variance (w i) ≤ 1 from sub_le_self _ (sq_nonneg _)))
        exact (b.bound i).trans (by norm_num)
      apply le_trans (mul_le_of_le_one_left (by positivity) g)
      rw [show (3:ℕ) = 2+1 by decide,pow_succ,sq_abs]
      exact mul_le_mul_of_nonneg_left (small i (mem_range.mp hi)) (sq_nonneg _)
    _ ≤ 2^(100*t)*tiny t := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right e (tiny_pos _).le
    _ ≤ 1/512 := by
      rw [tiny,inv_product (by omega : 100*t+312900*t=313000*t),← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (by simpa only [show (2:ℝ)^9 = 512 by norm_num] using r_two_le (by omega : 9 ≤ 312900*t))

end

end Symmetry
