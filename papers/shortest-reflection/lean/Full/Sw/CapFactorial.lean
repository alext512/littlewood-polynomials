import Sw.CapLarge
import Sw.SmallHigh

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

open Real

theorem factorial_price (pr : 1 ≤ r) (hr : r ≤ 2^40) (hn : 2^115 ≤ n)
    {x : ℝ} (px : 0 ≤ x) (q : x ≤ 2^(2*r)) :
    4 * √(2*(r:ℝ)+1) * 4^r * (r.factorial:ℝ) * x / (n:ℝ)^(r+1) < 1 / n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have f : (r.factorial:ℝ) ≤ ((2:ℝ)^40)^r :=
    by exact_mod_cast r.factorial_le_pow.trans (Nat.pow_le_pow_left hr _)
  have g : (4:ℝ) * √(2*(r:ℝ)+1) ≤ 2^25 := by
    have e : √(2*(r:ℝ)+1) ≤ 2^23 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num,by linarith [show (r:ℝ) ≤ 2^40 by exact_mod_cast hr]⟩
    linarith
  rw [div_lt_div_iff₀ (by positivity) pn,one_mul,pow_succ]
  apply mul_lt_mul_of_pos_right _ pn
  calc
    _ ≤ 2^25 * (2^2)^r * ((2:ℝ)^40)^r * 2^(2*r) := by
      rw [show (2:ℝ)^2=4 by norm_num]
      gcongr
    _ = (2:ℝ)^(25+2*r+40*r+2*r) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add]
    _ < (2:ℝ)^(115*r) := pow_lt_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _

theorem paper_48 (pr : 1 ≤ r) (hr : r ≤ H) :
    4 * √(2*(r:ℝ)+1) * 4^r * (r.factorial:ℝ) * ↑((basket frame3 (r+1)).eval 1)
      / (small:ℝ)^(r+1) < 1 / small := by
  apply factorial_price pr (hr.trans (by decide)) (large_enough (by decide))
    (by exact_mod_cast (basket_average frame3 (r+1)).1.le)
  exact_mod_cast (price_three (r+1)).trans
    (pow_le_pow_right₀ (by norm_num) (show r+1 ≤ 2*r by omega))

theorem ordinary_31 (pr : 1028811986701 ≤ r) (hr : r ≤ 1028812880430)
    (len : 2^115 ≤ n) :
    4 * √(2*(r:ℝ)+1) * 4^r * (r.factorial:ℝ) * ↑(frame31.cycle.eval 1)
      / (n:ℝ)^(r+1) < 1 / n := by
  have p : 0 < ((frame31.cycle.eval 1:ℤ):ℝ) := by exact_mod_cast frame31.cycle_average.1
  apply factorial_price (by omega) (by omega) len p.le
  rw [←Real.log_le_log_iff p (by positivity),Real.log_pow]
  push_cast
  have g : (1028811986701:ℝ) ≤ r := by exact_mod_cast pr
  have t := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith [LogTest.precise_two.1]) (Nat.cast_nonneg r)
  linarith [paper_67.1.trans_lt paper_67.2]

end Refinement

end
end Shortest.Frequency
