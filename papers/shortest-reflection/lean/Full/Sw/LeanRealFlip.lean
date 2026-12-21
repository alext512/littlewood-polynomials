import Sw.LeanContinue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Symmetry Reflection
variable {u U : Seq ℝ} {E : Finset ℕ} {f : Word}

theorem real_flip (h : Symmetry.act (s.complete k) U = 0) (n : ℕ) :
    ∃ V : Seq ℝ, (∀ i < n, V i = U (turn n i)) ∧ act (s.complete k) V = 0 := by
  let P := s.complete k
  have inv : act P.reverse U = 0 := act_kill (Smooth.invert s k) h
  have size : P.reverse.natDegree ≤ P.natDegree := mirror_len le_rfl
  refine ⟨continueReal P n (fun j => U (turn n j)),fun i hi => continueReal_start _ hi,
    continueReal_kill (s.complete_monic _) ?_⟩
  intro i hi
  change i+P.natDegree < n at hi
  have b := congrFun inv (n-1-i-P.natDegree)
  rw [act_range _ _ _ (size.trans_lt (Nat.lt_succ_self _)),←sum_range_reflect] at b
  rw [act_range P _ _ (Nat.lt_succ_self _)]
  refine Eq.trans (sum_congr rfl ?_) b
  intro j hj
  have g : j ≤ P.natDegree := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [coeff_reverse,revAt_le (by omega),show P.natDegree-(P.natDegree+1-1-j)=j by omega,
    show n-1-i-P.natDegree+(P.natDegree+1-1-j)=turn n (i+j) by unfold turn;omega]

theorem flip_zero (a : Aligned s k n w A) (h : act (s.complete k) U = 0) :
    ∑ i ∈ range n, (w (turn n i)-(A.coeff (turn n i):ℝ))*U i = 0 := by
  obtain ⟨V,l,b⟩ := real_flip h n
  rw [←sum_range_reflect]
  refine Eq.trans (sum_congr rfl ?_) (a V b)
  intro j hj
  change (w (turn n (turn n j))-(A.coeff (turn n (turn n j)):ℝ))*U (turn n j) = _
  rw [turn_turn (mem_range.mp hj),l j (mem_range.mp hj)]

end Refinement

end
end Shortest.Frequency
