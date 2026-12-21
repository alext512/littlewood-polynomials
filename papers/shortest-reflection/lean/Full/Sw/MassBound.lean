import Sw.NearMass

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem probability (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (b : Biased.budget V Q) (p : OddAt x) (eq : Agrees V w x)
    (t : Cleared V Q w x) :
    3/4 / (Q:ℝ)^k ≤ mass V w (target x) := by
  have pq : 0 < Q := lt_of_lt_of_le (by decide : 0 < 2) hq.two
  have z := paper_18 pq (target_mean eq p) bd b
  rw [eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr pq.ne'))] at z
  have r := congrArg Complex.re z
  rw [Complex.re_sum] at r
  rw [div_le_iff₀ (by positivity)]
  exact (term_sum hq h bd p t).trans (le_of_eq (by norm_cast at r; simpa only [Nat.cast_pow] using r.symm))

theorem direct (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (b : Biased.budget V Q) (p : OddAt x) (eq : Agrees V w x)
    (t : Cleared V Q w x) :
    ∃ s : Sample n, output V s = reading V x ∧ 0 < Biased.weight w s := by
  have pq : 0 < Q := lt_of_lt_of_le (by decide : 0 < 2) hq.two
  have z : 0 < mass V w (target x) := lt_of_lt_of_le (by positivity) (probability hq h bd b p eq t)
  by_contra! e
  apply not_le.mpr z
  apply sum_nonpos
  intro s _
  split
  · rename_i u
    exact e s ((output_iff p s).mp u)
  exact le_rfl

end Coins
end Criteria

end
end Shortest.Frequency
