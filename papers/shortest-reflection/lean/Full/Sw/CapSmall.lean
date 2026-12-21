import Sw.CapPrime

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

theorem price_part (s : Frame) (r : ℕ) :
    log (((basket s (r+1)).eval 1:ℤ):ℝ) ≤
      ((r:ℝ)+1)/1000 * ∑ v ∈ s.tests, log v.1 / (idx v).totient := by
  rw [basket,price_value,mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨p,_,_,hp,_⟩ := basic_log hv
  have g : (limit s (r+1) v:ℝ) * (1000*(idx v).totient) ≤ r+1 := by
    exact_mod_cast (Nat.mul_le_mul_right (1000*(idx v).totient) (min_le_right ..)).trans
      (Nat.div_mul_le_self (r+1) (1000*(idx v).totient))
  rw [div_mul_div_comm]
  apply (le_div_iff₀ (mul_pos (by norm_num) hp)).mpr
  convert mul_le_mul_of_nonneg_right g p using 1
  ring

theorem log_U (s : Frame) :
    0 ≤ log s.U ∧ log s.U ≤ (s.x:ℝ)*(7/10) := by
  refine ⟨log_nonneg (by exact_mod_cast s.uPos),?_⟩
  rw [Frame.U,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact mul_le_mul_of_nonneg_left (by linarith [LogTest.precise_two.2]) (Nat.cast_nonneg _)

theorem paper_43 (r : ℕ) :
    log (((basket frame3 (r+1)).eval 1:ℤ):ℝ) ≤
      ((r:ℝ)+1)/1000 * ∑ v ∈ frame3.tests, log v.1 / (idx v).totient ∧
    ((r:ℝ)+1)/1000 * ∑ v ∈ frame3.tests, log v.1 / (idx v).totient < r+1 := by
  refine ⟨price_part _ _,?_⟩
  obtain ⟨p,q⟩ := log_U frame3
  have g : log frame3.U ≤ 13 := q.trans (by change ((18:ℕ):ℝ)*(7/10) ≤ 13; norm_num)
  have f := (prime_fraction frame3).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p g 2) (by norm_num))
  apply (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ ((r:ℝ)+1)/1000)).trans_lt
  linarith [Nat.cast_nonneg (α:=ℝ) r]

end Refinement

end
end Shortest.Frequency
