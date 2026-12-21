import Sw.Spot
import Biased.Criterion

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

variable {s : Frame} {n k q G m j d : ℕ} {u w : Biased.Bias m} {g : Fin m → ℤ}

def gross (n : ℕ) := (2:ℝ)^84*lg n

theorem cost_test (a : j ≤ 2^42) (b : d ≤ 2^42) (n : ℕ) :
    (j:ℝ)*Real.log ((n^d:ℕ):ℝ) ≤ gross n := by
  have p := Real.log_natCast_nonneg n
  have h : Real.log n ≤ lg n :=
    le_div_iff₀ log2pos |>.mpr
      (mul_le_of_le_one_right p ((Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ)<2)).trans (by norm_num)))
  have f : (j:ℝ)*d ≤ 2^84 := by
    exact_mod_cast (Nat.mul_le_mul a b).trans (by decide : (2:ℕ)^42*2^42 ≤ 2^84)
  rw [Nat.cast_pow,Real.log_pow,←mul_assoc,gross]
  exact mul_le_mul f h p (by positivity)

theorem Survey.range_fine (t : Survey s k n G) : 0 ≤ fine G n ∧ fine G n ≤ 1/32 := by
  have p := t.positive
  refine ⟨by unfold fine; positivity,t.small.trans ?_⟩
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (32:ℝ) ≤ 2^5).trans (pow_le_pow_right₀ (by norm_num)
      (by have := t.lower; omega)))

theorem Survey.fine_gross (t : Survey s k n G) : fine G n*gross n ≤ 1/512 := by
  have h : (512:ℝ)*2^84 ≤ 2^G := (by norm_num : (512:ℝ)*2^84 ≤ 2^93).trans
    (pow_le_pow_right₀ (by norm_num) (by have := t.lower; omega))
  have p := t.positive
  rw [fine,gross,inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right h p.le]

theorem cubic_item {w u H : ℝ} (hw : |w| ≤ 1) (hu : |u| ≤ H) :
    Biased.variance w * |w| * |u|^3 ≤ H*(Biased.variance w*u^2) := by
  have p := Biased.var_nonneg hw
  rw [pow_succ,sq_abs]
  calc
    _ ≤ Biased.variance w*1*(u^2*H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw p)
        (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

theorem square_item {w u : ℝ} (hu : |u| ≤ 1/32) :
    Biased.variance w*u^2 ≤ 1/32 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  exact (mul_le_of_le_one_left (sq_nonneg u) (sub_le_self 1 (sq_nonneg w))).trans
    (h.trans (by norm_num))

theorem Survey.tested (t : Survey s k n G) (bd : Biased.bounded w)
    (e : Biased.energy w u ≤ gross n)
    (tiny : ∀ i, |u i| ≤ fine G n ∨ Biased.variance (w i)=0)
    (eq : ∃ z : ℤ, (∑ i, w i*u i) - ∑ i, (g i:ℝ) = 2*z) :
    Biased.Tested w u g := by
  refine ⟨?_,?_,eq⟩
  · intro i
    rcases tiny i with h|h
    · exact square_item (h.trans t.range_fine.2)
    rw [h]; norm_num
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left e t.range_fine.1) t.fine_gross)
  rw [Biased.energy,mul_sum]
  apply sum_le_sum
  intro i _
  rcases tiny i with h|h
  · exact cubic_item (bd i) h
  simp [h]

end
end Shortest.Frequency
