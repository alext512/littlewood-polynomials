import Sw.BitMoment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

def cutoff (Q : ℕ) := 1+((168781724:ℕ):ℝ)*lg Q

theorem cutoff_bounds (hq : NormQ Q) (h : k ≤ 168781724) :
    1 + k*log Q ≤ cutoff Q ∧ cutoff Q < 2^73 := by
  refine ⟨?_,(hq.budget h).1⟩
  have v : log Q ≤ lg Q := by
    conv_lhs => rw [←div_mul_cancel₀ (log Q) log2pos.ne']
    exact mul_le_of_le_one_right (lg_pos _) (real_two.2.le.trans (by norm_num))
  have hk : (k:ℝ) ≤ ((168781724:ℕ):ℝ) := by exact_mod_cast h
  have t := mul_le_mul hk v (Real.log_natCast_nonneg _) (by positivity)
  unfold cutoff
  linarith only [t]

theorem far_one (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (x : Fin n → ℤ) (e : cutoff Q < variation w (angles V a)) :
    ‖term V w x a‖ ≤ 1/4 / (Q:ℝ)^k := by
  have p := hq.two
  have hp : (0:ℝ) < Q := by positivity
  have z : ((k:ℝ)*log Q) ≤ 8*variation w (angles V a) - 3 := by
    linarith [(cutoff_bounds hq h).1,mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg Q)]
  have l : exp (-3) ≤ 1/4 := by
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (3:ℝ)])
  apply (decay bd x V a).trans
  refine (exp_le_exp.mpr (by linarith : -8*variation w (angles V a) ≤ -3 - k*log Q)).trans ?_
  rw [exp_sub,exp_nat_mul,exp_log hp]
  exact div_le_div_of_nonneg_right l (by positivity)

theorem tail_total (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (x : Fin n → ℤ) (V : Table n k) :
    ∑ a ∈ (univ : Finset (Mode k Q)).filter (fun a => cutoff Q < variation w (angles V a)),
      ‖term V w x a‖ < 1/2 := by
  have p := hq.two
  have hp : (0:ℝ) < (Q:ℝ)^k := by positivity
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 1/4 / (Q:ℝ)^k)
    (fun a ha => far_one hq h bd x (mem_filter.mp ha).2)) ?_
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by positivity)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,count_modes,mul_div_cancel₀ _ hp.ne']
  norm_num

end Coins
end Criteria

end
end Shortest.Frequency
