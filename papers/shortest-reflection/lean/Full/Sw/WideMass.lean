import Sw.WideFar

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

open Criteria Criteria.Coins Biased
variable {w : Bias m} {x : Fin m → ℤ} {V : Table m d}

def Clears (n k : ℕ) (V : Table m d) (Q : ℕ) (w : Bias m) (x : Fin m → ℤ) : Prop :=
  ∀ a : Mode d Q, variation w (angles V a) ≤ cost n k →
    (∀ i, |angles V a i| ≤ √(limit n)) ∧ ∑ i, angles V a i*(w i-(x i:ℝ)) = 0

theorem sum_floor (hq : 0 < Q) (h : 1 + d*log Q ≤ cost n k)
    (pn : 2^5703028 ≤ n) (hi : k ≤ 1028812880431) (bd : Biased.bounded w)
    (p : OddAt x) (t : Clears n k V Q w x) :
    3/4 ≤ ∑ a : Mode d Q, (term V w (target x) a).re := by
  classical
  have pq : 0 < Q := hq
  let c := 1/4 / (Q:ℝ)^d
  have pc : 0 ≤ c := by unfold c; positivity
  have b (a : Mode d Q) :
      (if a = origin d pq then 1+c else 0) - c ≤ (term V w (target x) a).re := by
    split
    · rename_i e; rw [e,Coins.origin_term,Complex.one_re,add_sub_cancel_right]
    rw [zero_sub]
    rcases le_or_gt (variation w (angles V a)) (cost n k) with l|l
    · obtain ⟨tiny,pair⟩ := t a l
      rw [term_eq p pair]
      exact (neg_nonpos.mpr pc).trans (arc pn hi bd tiny l).2.2.le
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (Wide.far_one hq h bd _ l))).1
  have z := sum_le_sum (s:=univ) (fun a _ => b a)
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,nsmul_eq_mul,count_modes] at z
  have e : (Q:ℝ)^d*c = 1/4 := mul_div_cancel₀ _ (by positivity : (Q:ℝ)^d ≠ 0)
  rw [e] at z
  linarith

theorem density (hq : 0 < Q) (h : 1 + d*log Q ≤ cost n k)
    (pn : 2^5703028 ≤ n) (hi : k ≤ 1028812880431) (bd : Biased.bounded w)
    (b : Biased.budget V Q) (p : OddAt x) (eq : Agrees V w x)
    (t : Clears n k V Q w x) :
    3/4 / (Q:ℝ)^d ≤ mass V w (target x) := by
  have pq : 0 < Q := hq
  have z := paper_18 pq (target_mean eq p) bd b
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr pq.ne'))] at z
  have r := congrArg Complex.re z
  rw [Complex.re_sum] at r
  rw [div_le_iff₀ (by positivity)]
  exact (sum_floor hq h pn hi bd p t).trans (le_of_eq (by norm_cast at r; simpa only [Nat.cast_pow] using r.symm))

end Wide

end
end Shortest.Frequency
