import Sw.WideColumns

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

structure Certificate (n k Q : ℕ) (V : Table m d) (w : Bias m) (x : Fin m → ℤ) : Prop where
  budget : Biased.budget V Q
  mean : matchMean V w (target x)
  paper_72 : (mass V w (target x):ℂ) =
    (∑ a : Mode d Q, term V w (target x) a) / (Q:ℂ)^d
  tail : ∑ a ∈ (univ : Finset (Mode d Q)).filter (fun a => cost n k < variation w (angles V a)),
      ‖term V w (target x) a‖ < 1/2
  positive : ∀ a : Mode d Q, variation w (angles V a) ≤ cost n k →
    0 < (term V w (target x) a).re
  lower : 3/4 / (Q:ℝ)^d ≤ mass V w (target x)
  attained : ∃ y, Reached V w x y

theorem certificate (hq : 0 < Q) (h : 1 + d*log Q ≤ cost n k)
    (pn : 2^5703028 ≤ n) (hi : k ≤ 1028812880431) (bd : Biased.bounded w)
    (b : Biased.budget V Q) (p : OddAt x) (eq : Agrees V w x)
    (t : Clears n k V Q w x) : Certificate n k Q V w x := by
  have z := density hq h pn hi bd b p eq t
  refine ⟨b,target_mean eq p,paper_18 hq (target_mean eq p) bd b,
    Wide.tail_total hq h bd _ _,?_,z,?_⟩
  · intro a ha
    obtain ⟨small,pair⟩ := t a ha
    rw [term_eq p pair]
    exact (arc pn hi bd small ha).2.2
  have pos : 0 < mass V w (target x) := lt_of_lt_of_le (by positivity) z
  have ex : ∃ s : Sample m, output V s = reading V x ∧ 0 < Biased.weight w s := by
    by_contra! e
    apply not_le.mpr pos
    apply sum_nonpos
    intro s _
    split
    · rename_i u
      exact e s ((output_iff p s).mp u)
    exact le_rfl
  obtain ⟨s,e,f⟩ := ex
  exact ⟨fun i => Biased.sign (s i),fun i => by unfold Biased.sign; split <;> simp,
    fun j => congrFun e j,forced_row f⟩

end Wide

end
end Shortest.Frequency
