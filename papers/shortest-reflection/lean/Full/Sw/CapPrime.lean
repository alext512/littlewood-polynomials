import Sw.CapLog

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

theorem price_value {f : Tag → ℕ} (s : Frame) :
    log (((s.mult f).eval 1:ℤ):ℝ) = ∑ v ∈ s.tests, (f v:ℝ)*log v.1 := by
  rw [Frame.mult,eval_prod,Int.cast_prod,Real.log_prod]
  · refine sum_congr rfl fun v hv => ?_
    have p := (Frame.member.mp hv).1
    rw [eval_pow,factor,idx,phi_layer p,layer_eval,Int.cast_pow,
      Int.cast_natCast,log_pow]
  intro v hv
  have p := (Frame.member.mp hv).1
  have q := p.pos
  rw [eval_pow,factor,idx,phi_layer p,layer_eval,Int.cast_pow,Int.cast_natCast]
  positivity

theorem basic_log (h : v ∈ s.tests) :
    0 ≤ log (v.1) ∧ log v.1 ≤ log s.U ∧ 0 < (idx v:ℝ) ∧
    0 < ((idx v).totient:ℝ) ∧ (idx v:ℝ) ≤ 2*(idx v).totient := by
  obtain ⟨p,b,_⟩ := Frame.member.mp h
  have t := idx_pos h
  have y := Nat.totient_pos.mpr t
  refine ⟨log_nonneg (by exact_mod_cast p.one_le),
    Real.log_le_log (by exact_mod_cast p.pos) ?_,by exact_mod_cast t,by exact_mod_cast y,?_⟩
  · exact_mod_cast (Nat.le_self_pow (by omega : v.2+1 ≠ 0) v.1).trans b
  exact_mod_cast phi_twice p

theorem prime_fraction (s : Frame) :
    ∑ v ∈ s.tests, log v.1 / (idx v).totient ≤ 2*(log s.U)^2 := by
  have p := log_nonneg (show (1:ℝ) ≤ s.U by exact_mod_cast s.uPos)
  calc
    _ ≤ ∑ v ∈ s.tests, 2 * log s.U * (1/(idx v:ℝ)) := by
      refine sum_le_sum fun v hv => ?_
      obtain ⟨_,l,i,t,b⟩ := basic_log hv
      rw [←mul_div_assoc,mul_one,div_le_div_iff₀ t i]
      exact (mul_le_mul_of_nonneg_right l i.le).trans
        ((mul_le_mul_of_nonneg_left b p).trans (le_of_eq (by ring)))
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (harmonic_tests s)
        (mul_nonneg (by norm_num) p)).trans (le_of_eq (by ring))

end Refinement

end
end Shortest.Frequency
