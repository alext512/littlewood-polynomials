import Sw.LeanMoved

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

def continueReal (A : ℤ[X]) (n : ℕ) (g : Seq ℝ) (i : ℕ) : ℝ :=
  if i < n then g i else
    - ∑ j ∈ range A.natDegree, (A.coeff j:ℝ) *
      (if _h : i-A.natDegree+j < i then continueReal A n g (i-A.natDegree+j) else 0)
termination_by i

variable {g : Seq ℝ}

theorem continueReal_start (A : ℤ[X]) {i : ℕ} (h : i < n) :
    continueReal A n g i = g i := by
  rw [continueReal,if_pos h]

theorem continueReal_kill {A : ℤ[X]} (a : A.Monic)
    (h : ∀ i, i+A.natDegree < n → act A g i = 0) : act A (continueReal A n g) = 0 := by
  funext i
  by_cases t : i + A.natDegree < n
  · rw [act_congr (v := g) (fun j hj => continueReal_start _ (by omega : i+j < n))]
    exact h i t
  change act A (continueReal A n g) i = 0
  rw [act_range _ _ _ (Nat.lt_succ_self _),sum_range_succ,a.coeff_natDegree,
    Int.cast_one,one_mul]
  have eq : continueReal A n g (i+A.natDegree) =
      -(∑ j ∈ range A.natDegree, (A.coeff j : ℝ) * continueReal A n g (i+j)) := by
    conv => lhs; rw [continueReal, if_neg t]
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [dif_pos (by omega),Nat.add_sub_cancel]
  rw [eq]
  simp

end Refinement

end
end Shortest.Frequency
