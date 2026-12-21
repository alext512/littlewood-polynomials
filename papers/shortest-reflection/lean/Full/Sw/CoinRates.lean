import Sw.MassBound

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem enough (h : ∀ i, 2 * ∑ j, |V j i| < (Q:ℤ)) : Biased.budget V Q := by
  intro i
  have p : 0 ≤ ∑ j, |V j i| := sum_nonneg (fun _ _ => abs_nonneg _)
  linarith [h i]

theorem whole_rate (e : NormQ Q) (h : k ≤ 168781724)
    (pn : 2 ≤ n) (hn : n ≤ 2^61182)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees (naturalTable n k) w x)
    (p : Meets (readTable false n k) Q w x) :
    3/4 / (Q:ℝ)^k ≤ mass (naturalTable n k) w (target x) :=
  probability e h bd.bounded (enough (e.whole h pn hn)) odd eq (whole e h bd p)

theorem half_rate {w : Bias (m+m)} {x : Fin (m+m) → ℤ}
    (e : NormQ Q) (h : k ≤ 168781724) (pn : 2 ≤ m+m) (hn : m+m ≤ 2^61182)
    (l : Anti w) (r : Anti x)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees (naturalTable (m+m) k) w x)
    (p : Meets (readTable true (m+m) k) Q w x) :
    3/4 / (Q:ℝ)^k ≤ mass (halfV (-1) (naturalTable (m+m) k)) (front w) (target (front x)) :=
  probability e h (fun i => bd.bounded (leftOf i)) (enough (e.folded h pn hn))
    (fun i => odd (leftOf i)) (half_agreement eq l r) (half e h bd p l r)

end Coins
end Criteria

end
end Shortest.Frequency
