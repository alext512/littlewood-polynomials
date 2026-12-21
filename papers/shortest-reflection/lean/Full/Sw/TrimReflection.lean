import Sw.TrimStart
import Sw.LeanProjectOdd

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

theorem trimmed_invert (s : Frame) (k : ℕ) : kept s k ∣ (kept s k).reverse := by
  rw [kept,reverse_mul_of_domain,flip_first,flip_all,mul_assoc]
  exact dvd_mul_left _ _

theorem kept_monic (s : Frame) (k : ℕ) : (kept s k).Monic := by
  refine Monic.mul ((monic_X_sub_C (1:ℤ)).pow k) ?_
  apply monic_prod_of_monic
  intro v hv
  exact (cyclotomic.monic _ _).pow _

theorem trimmed_flip (h : Symmetry.act (kept s k) U = 0) (n : ℕ) :
    ∃ V : Seq ℝ, (∀ i < n, V i = U (turn n i)) ∧ act (kept s k) V = 0 := by
  let P := kept s k
  have inv : act P.reverse U = 0 := act_kill (trimmed_invert s k) h
  have size : P.reverse.natDegree ≤ P.natDegree := mirror_len le_rfl
  refine ⟨continueReal P n (fun j => U (turn n j)),fun i hi => continueReal_start _ hi,
    continueReal_kill (kept_monic s k) ?_⟩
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

theorem trimmed_zero (a : AlignedWith (basket s k) k n w A) (h : act (kept s k) U = 0) :
    ∑ i ∈ range n, (w (turn n i)-(A.coeff (turn n i):ℝ))*U i = 0 := by
  obtain ⟨V,l,b⟩ := trimmed_flip h n
  rw [←sum_range_reflect]
  refine Eq.trans (sum_congr rfl ?_) (a V b)
  intro j hj
  change (w (turn n (turn n j))-(A.coeff (turn n (turn n j)):ℝ))*U (turn n j) = _
  rw [turn_turn (mem_range.mp hj),l j (mem_range.mp hj)]

theorem trimmed_project (a : AlignedWith (basket s k) k n w A)
    (eq : C (2:ℤ)*F = A + flipAt (n-1) r A) :
    AlignedWith (basket s k) k n (project n r w) F := by
  intro U h
  trans (1/2:ℝ)*(∑ i ∈ range n, (w i-(A.coeff i:ℝ))*U i) +
      ((-1:ℝ)^r/2)*(∑ i ∈ range n, (w (turn n i)-(A.coeff (turn n i):ℝ))*U i)
  · rw [mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : 2*(F.coeff i:ℝ) = A.coeff i + (-1:ℝ)^r*A.coeff (turn n i) := by
      exact_mod_cast flip_read eq (mem_range.mp hi)
    have eq' : (F.coeff i:ℝ) = ((A.coeff i:ℝ)+(-1:ℝ)^r*A.coeff (turn n i))/2 := by linarith
    rw [project,eq']
    ring
  rw [a U h,trimmed_zero a h,mul_zero,mul_zero,add_zero]

end Refinement

end
end Shortest.Frequency
