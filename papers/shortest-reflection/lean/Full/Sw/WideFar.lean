import Sw.WideArc
import Sw.MassBound

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

variable {w : Seq ℝ} {Y : ℤ[X]} {u' v' : Biased.Bias n} {g' : Fin n → ℤ}
    {σ : ℤ} {V : Biased.Table n d} {a : Biased.Mode d Q}

open Criteria Criteria.Coins
variable {Y' : Fin n → ℤ} {W : Biased.Bias (m+m)}
  {A : Biased.Table (m+m) d} {Z : Fin (m+m) → ℤ}

open Biased
variable {U : Bias n} {B : Table n k} {a' : Mode k Q}

theorem count_cost (n k : ℕ) :
    1+((k+923521:ℕ):ℝ)*log (modulus n) ≤ cost n k :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (dyadic _).2 (Nat.cast_nonneg _))

theorem far_one (p : 0 < Q) (h : 1 + k*log Q ≤ z) (bd : Biased.bounded U)
    (x : Fin n → ℤ) (e : z < variation U (angles B a')) :
    ‖term B U x a'‖ ≤ 1/4 / (Q:ℝ)^k := by
  have hp : (0:ℝ) < Q := by positivity
  have j : ((k:ℝ)*log Q) ≤ 8*variation U (angles B a') - 3 := by
    linarith [h,mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg Q)]
  have l : exp (-3) ≤ 1/4 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3:ℝ)])
  apply (decay bd x B a').trans
  refine (exp_le_exp.mpr (by linarith : -8*variation U (angles B a') ≤ -3 - k*log Q)).trans ?_
  rw [exp_sub,exp_nat_mul,exp_log hp]
  exact div_le_div_of_nonneg_right l (by positivity)

theorem tail_total (p : 0 < Q) (h : 1 + k*log Q ≤ z) (bd : Biased.bounded U)
    (x : Fin n → ℤ) (V : Table n k) :
    ∑ a ∈ (univ : Finset (Mode k Q)).filter (fun a => z < variation U (angles V a)),
      ‖term V U x a‖ < 1/2 := by
  have hp : (0:ℝ) < (Q:ℝ)^k := by positivity
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 1/4 / (Q:ℝ)^k)
    (fun a ha => far_one p h bd x (mem_filter.mp ha).2)) ?_
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by positivity)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,count_modes,mul_div_cancel₀ _ hp.ne']
  norm_num

end Wide

end
end Shortest.Frequency
