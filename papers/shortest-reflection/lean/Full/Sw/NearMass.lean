import Sw.CashModes

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem real_near (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (tiny : ∀ i, |u i| < exp (-21000)) (lo : variation w u ≤ cutoff Q) :
    0 < (∏ i, core w u i).re := by
  apply real_positive
  · intro j
    exact (by norm_num : (1:ℝ)/2 ≤ 3/4).trans (cubic_point (bd _) (tiny j)).1
  have b (j : Fin n) : |(core w u j).im| ≤
      60*exp (-21000)*(prob (w j)*(1-prob (w j))*u j^2) := by
    refine (cubic_point (bd j) (tiny j)).2.1.trans ?_
    have e : 0 ≤ prob (w j)*(1-prob (w j)) := by
      rw [show prob (w j)*(1-prob (w j)) = variance (w j) / 4 by unfold prob variance; ring]
      exact div_nonneg (var_nonneg (bd j)) (by norm_num)
    rw [pow_succ,sq_abs]
    have m := mul_le_mul_of_nonneg_left (tiny j).le
      (show 0 ≤ prob (w j)*(1-prob (w j))*u j^2 by positivity)
    linarith only [m]
  refine le_trans (sum_le_sum (fun j _ => b j)) ?_
  rw [←mul_sum]
  have z := mul_le_mul_of_nonneg_left (lo.trans (cutoff_bounds hq h).2.le)
    (show 0 ≤ 60*exp (-21000) by positivity)
  exact z.trans (by linarith only [exp_small])

theorem origin_term (V : Table n k) (w : Bias n) (x : Fin n → ℤ) (p : 0 < Q) :
    term V w x (origin k p) = 1 := by
  have e (i : Fin n) : angles V (origin k p) i = 0 := by
    norm_num [angles,angular,origin,center,Int.floor_eq_iff]
  simp [term,e]

theorem term_sum (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (p : OddAt x) (t : Cleared V Q w x) :
    3/4 ≤ ∑ a : Mode k Q, (term V w (target x) a).re := by
  classical
  have pq : 0 < Q := lt_of_lt_of_le (by decide : 0 < 2) hq.two
  let c := 1/4 / (Q:ℝ)^k
  have pc : 0 ≤ c := by unfold c; positivity
  have b (a : Mode k Q) :
      (if a = origin k pq then 1+c else 0) - c ≤ (term V w (target x) a).re := by
    split
    · rename_i e; rw [e,origin_term,Complex.one_re,add_sub_cancel_right]
    rw [zero_sub]
    rcases le_or_gt (variation w (angles V a)) (cutoff Q) with l|l
    · obtain ⟨tiny,pair⟩ := t a l
      rw [term_eq p pair]
      exact (neg_nonpos.mpr pc).trans (real_near hq h bd tiny l).le
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (far_one hq h bd _ l))).1
  have z := sum_le_sum (s:=univ) (fun a _ => b a)
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,nsmul_eq_mul,count_modes] at z
  have e : (Q:ℝ)^k*c = 1/4 := mul_div_cancel₀ _ (by positivity : (Q:ℝ)^k ≠ 0)
  rw [e] at z
  linarith

end Coins
end Criteria

end
end Shortest.Frequency
