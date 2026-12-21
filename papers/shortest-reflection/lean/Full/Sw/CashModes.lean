import Sw.CoinPair

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

theorem low_money (hq : NormQ Q) (h : k ≤ 168781724) (bd : Interior w)
    (lo : variation w u ≤ cutoff Q) : ∑ i, u i^2 ≤ 2^81 := by
  calc
    _ ≤ 40 * variation w u := by
      rw [variation,mul_sum]
      apply sum_le_sum
      intro i _
      rw [←mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (by unfold prob; linarith [(variance_lower (bd i)).1])
    _ ≤ 40 * 2^73 := mul_le_mul_of_nonneg_left (lo.trans (cutoff_bounds hq h).2.le) (by norm_num)
    _ ≤ _ := by norm_num

theorem whole (hq : NormQ Q) (h : k ≤ 168781724) (bd : Interior w)
    (p : Meets V Q w x) : Cleared V Q w x := fun a lo =>
  p a ((low_money hq h bd lo).trans (by norm_num : (2:ℝ)^81 ≤ 2^82))

variable {A : Table (m+m) k} {W : Bias (m+m)} {Y : Fin (m+m) → ℤ}

def halfAngle (a : Mode k Q) (p : 0 < Q) : Mode k (2*Q) :=
  fun i => ⟨(a i).val,(a i).isLt.trans_le (by omega)⟩

theorem half_angle (V : Table n k) (a : Mode k Q) (p : 0 < Q) :
    frac V (halfAngle a p) = angles V a := by
  funext j
  rw [centering,angles]
  simp only [phaseRow,angular,Nat.cast_mul,Nat.cast_ofNat,halfAngle]
  rw [show (2:ℝ)/(2*(Q:ℝ))=1/Q by field_simp]

theorem half (hq : NormQ Q) (h : k ≤ 168781724) (bd : Interior W)
    (p : Meets (totalV (-1) A) Q W Y) (w : Anti W) (x : Anti Y) :
    Cleared (halfV (-1) A) Q (front W) (front Y) := by
  intro a lo
  have pq : 0 < Q := lt_of_lt_of_le (by decide : 0 < 2) hq.two
  have B : Close (angles (totalV (-1) A) a) := by
    rw [Close,←half_angle _ a pq,full_cost,half_angle]
    exact (mul_le_mul_of_nonneg_left (low_money hq h (w:=front W)
      (fun i => bd (leftOf i)) lo) (by norm_num)).trans (by norm_num)
  obtain ⟨small,dot⟩ := p _ B
  rw [←half_angle _ a pq] at small dot
  refine ⟨fun i => by simpa only [left_frac,half_angle] using small (leftOf i),?_⟩
  rw [no_ties small,half_angle,pair_sum] at dot
  have t : 2*(∑ i, angles (halfV (-1) A) a i*(front W i-((front Y i:ℤ):ℝ))) = 0 := by
    rw [←dot,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [doubled_left,doubled_right,rightOf,w (leftOf i),x (leftOf i),front,front]
    push_cast
    ring
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

end Coins
end Criteria

end
end Shortest.Frequency
