import Arithmetic.Arc

/-! Discrete coefficient readout on the circle. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {P : ℂ[X]} {z : ℂ} {n i j k : ℕ} {S : ℝ}

theorem window_delta (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hi : i < n) (hj : j < n) :
    eval (z^j) (window (z^i) n) = if j = i then 1 else 0 := by
  have he (r : ℕ) : (z^r)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have h0 := pow_ne_zero i (hz.ne_zero hn.ne')
  split_ifs with h
  · rw [h,window_at h0 hn]
  · exact window_off (he _) h0 (he _) (fun hh => h (hz.pow_inj hj hi hh))

theorem circle_readout (hz : IsPrimitiveRoot z n) (hp : P.natDegree < n) (hi : i < n) :
    ∑ r ∈ range n, (z^i)⁻¹^r / (n:ℂ) * eval (z^r) P = P.coeff i := by
  have hn := Nat.zero_lt_of_lt hi
  have he (x : ℂ) : eval x P = ∑ j ∈ range n, P.coeff j * x^j := by
    conv_lhs => rw [← word_of_coeff hn (show P.natDegree ≤ n-1 by omega)]
    simp only [wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  simp only [he,mul_sum]
  rw [sum_comm]
  calc _
      = ∑ j ∈ range n, P.coeff j * eval (z^j) (window (z^i) n) := by
        refine sum_congr rfl fun j _ => ?_
        rw [window,wordPoly,eval_finset_sum,mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [eval_mul,eval_C,eval_pow,eval_X,← pow_mul,← pow_mul (z) j r,Nat.mul_comm r j]
        ring
    _ = _ := by
      rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
      · simp [window_delta hn hz hi hi]
      · intro j hj hji
        rw [window_delta hn hz hi (mem_range.mp hj),if_neg hji,mul_zero]

theorem circle_coeff (hP : P.natDegree < n) (hi : i < n)
    (h : ∀ z, ‖z‖ = 1 → ‖eval z P‖ ≤ S) : ‖P.coeff i‖ ≤ S := by
  have hn := Nat.zero_lt_of_lt hi
  let z := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hu := primitive_norm hn hz
  rw [← circle_readout hz hP hi]
  refine (norm_sum_le _ _).trans ?_
  have hw (r : ℕ) (_hr : r ∈ range n) :
      ‖(z^i)⁻¹^r / (n:ℂ) * eval (z^r) P‖ ≤ (n:ℝ)⁻¹ * S := by
    rw [norm_mul,window_norm (by rw [norm_pow,hu,one_pow] : ‖z^i‖ = 1)]
    exact mul_le_mul_of_nonneg_left (h _ (by rw [norm_pow,hu,one_pow])) (by positivity)
  have he := sum_le_card_nsmul _ _ _ hw
  rwa [card_range,nsmul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at he

def circlePoly (P : ℂ[X]) (k : ℕ) :=
  ∑ j ∈ range (k+1), C (P.coeff j) * (C (4:ℂ)⁻¹ * (X+1)^2)^j * X^(k-j)

theorem circle_degree (P : ℂ[X]) (k : ℕ) : (circlePoly P k).natDegree < 2*k+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have he : (C (4:ℂ)⁻¹ * (X+1)^2).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add,natDegree_pow]
    have ht : (X+1:ℂ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left 2 ht).trans (by omega)
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add_right natDegree_mul_le _) ?_)
  rw [natDegree_C,zero_add,natDegree_pow,natDegree_X_pow]
  have := Nat.mul_le_mul_left j he
  have := mem_range.mp hj
  omega

theorem circle_eval (hP : P.natDegree ≤ k) (hz : z ≠ 0) :
    eval z (circlePoly P k) = eval (arc z) P * z^k := by
  have he : eval (arc z) P = ∑ i ∈ range (k+1), P.coeff i * arc z ^ i := by
    conv_lhs => rw [← word_of_coeff (Nat.succ_pos k) (by omega : P.natDegree ≤ k+1-1)]
    simp only [wordPoly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  have hq : (4:ℂ)⁻¹ * (z+1)^2 = arc z * z := by rw [arc]; field_simp; ring
  rw [circlePoly,eval_finset_sum,he,sum_mul]
  apply sum_congr rfl
  intro j hj
  have ht := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X,hq]
  rw [mul_pow,mul_assoc (P.coeff j),mul_assoc (arc z ^ j),← pow_add,Nat.add_sub_of_le ht]
  ring

end
end Arithmetic
