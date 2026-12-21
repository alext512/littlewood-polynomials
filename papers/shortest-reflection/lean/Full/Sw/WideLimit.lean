import Sw.WideCost

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

theorem enough (h : 2^5703028 ≤ n) : 2 ≤ n :=
  Nat.le_trans (show 2 ≤ 2^2 by decide)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 5703028)).trans h)

theorem bin_cubic (h : 2^5703028 ≤ n) :
    (2:ℝ)^5702937 * (lg n)^3 ≤ n :=
  cube_charge (g:=2851284) (by decide) (by decide) h

theorem cubic (h : 2^5703028 ≤ n) : (2:ℝ)^5702937 * (log n)^3 ≤ n :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg n)
    (dyadic n).2 3) (by positivity)).trans (bin_cubic h)

theorem exp_bound (k : ℕ) (g : 5702574 ≤ k) :
    ((2:ℝ)^k)⁻¹ < exp (-3952000) := by
  rw [←Real.exp_log (by positivity : 0 < ((2:ℝ)^k)⁻¹),Real.exp_lt_exp,Real.log_inv,
    Real.log_pow,neg_lt_neg_iff]
  have v := LogTest.precise_two.1
  have b : (5702574:ℝ) ≤ k := by exact_mod_cast g
  exact lt_of_lt_of_le (by linarith only [v] : 3952000 < 5702574*log 2)
    (mul_le_mul_of_nonneg_right b log2pos.le)

theorem paper_73_upper (pn : 2^5703028 ≤ n) :
    limit n < exp (-3952000) := by
  have e := enough pn
  have a : 0 < n := by omega
  have m := lg_two.ge.trans (lg_le e)
  have f : log n ≤ lg n ^ 3 := (dyadic n).2.trans
    (le_self_pow₀ m (by decide : (3:ℕ) ≠ 0))
  apply lt_of_le_of_lt _ (exp_bound 5702574 le_rfl)
  rw [limit,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    mul_right_comm,←pow_add]
  exact (mul_le_mul_of_nonneg_left f (by positivity)).trans (bin_cubic pn)

end Wide

end
end Shortest.Frequency
