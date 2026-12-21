import Sw.CapSmall

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

theorem price_whole (s : Frame) (a : 2*s.cap ≤ s.U) :
    log ((s.cycle.eval 1:ℤ):ℝ) ≤ s.U * log s.U ^ 2 + s.U * log s.U := by
  rw [Frame.cycle,price_value]
  have p := (log_U s).1
  calc
    _ ≤ ∑ v ∈ s.tests, ((s.U:ℝ)*(1/(idx v:ℝ))*log s.U + log s.U) := by
      apply sum_le_sum
      intro v hv
      obtain ⟨l,u,b,_⟩ := basic_log hv
      have m : (s.U / idx v:ℕ) * (idx v:ℝ) ≤ s.U := by exact_mod_cast Nat.div_mul_le_self ..
      have g : (s.count v:ℝ) ≤ (s.U:ℝ)*(1/(idx v:ℝ))+1 := by
        have f := (le_div_iff₀ b).mpr m
        rw [←mul_div_assoc,mul_one]
        exact le_trans (by exact_mod_cast multiple_cost a hv :
          (s.count v:ℝ) ≤ ((s.U/idx v:ℕ):ℝ)+1) (add_le_add_right f _)
      exact (mul_le_mul g u l (by positivity)).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←mul_sum,sum_const,nsmul_eq_mul]
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (harmonic_tests s) (Nat.cast_nonneg _)) p).trans
          (le_of_eq (by ring))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.card) p

theorem paper_67 :
    log ((frame31.cycle.eval 1:ℤ):ℝ) ≤
      2*2^24 * log (2^25)^2 + 2^25*log (2^25) ∧
    2*2^24 * log (2^25)^2 + 2^25*log (2^25) < 1028811986701 := by
  constructor
  · have g := price_whole frame31 (by decide)
    change log ((frame31.cycle.eval 1:ℤ):ℝ) ≤
      (↑(2^25:ℕ):ℝ) * log ↑(2^25:ℕ)^2 + ↑(2^25:ℕ)*log ↑(2^25:ℕ) at g
    norm_num at g ⊢
    exact g
  have p : 0 ≤ log ((2:ℝ)^25) := log_nonneg (by norm_num)
  have q : log ((2:ℝ)^25) ≤ 18 := by
    rw [log_pow]; norm_num; linarith [LogTest.precise_two.2]
  linarith [pow_le_pow_left₀ p q 2]

end Refinement

end
end Shortest.Frequency
