import Sw.TestSize

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

theorem center_add (x : ℝ) (t : ℤ) : center (x + (t:ℝ)) = center x := by
  rw [center,center,add_right_comm x (t:ℝ),Int.floor_add_intCast,Int.cast_add]
  ring

def twice (p : 0 < Q) (a : Biased.Mode k Q) : Biased.Mode k Q :=
  fun i => ⟨(2*(a i).val)%Q,Nat.mod_lt _ p⟩

theorem same_angle (p : 0 < Q) (a : Biased.Mode k Q) (V : Biased.Table n k) :
    frac V a = angles V (twice p a) := by
  funext i
  let t : ℤ := ∑ j : Fin k, (((2*(a j).val)/Q:ℕ):ℤ)*V i j
  have b : Biased.phaseRow V a i = angular V (twice p a) i + t := by
    unfold Biased.phaseRow angular t
    rw [Int.cast_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul,Int.cast_natCast]
    have e : (2:ℝ)*(a j).val = (twice p a j).val+(Q:ℝ)*(((2*(a j).val)/Q:ℕ):ℝ) := by
      exact_mod_cast (Nat.mod_add_div (2*(a j).val) Q).symm
    field_simp
    linarith only [congrArg (· * (V i j:ℝ)) e]
  simp only [frac,Biased.residual,rowRound,Int.cast_neg,←sub_eq_add_neg]
  change center (Biased.phaseRow V a i) = center (angular V (twice p a) i)
  rw [b,center_add]

theorem center_neg_alt (x : ℝ) :
    center (-x) = -center x ∨ (center x = -1/2 ∧ center (-x) = -1/2) := by
  have h := centered x
  have g := centered (-x)
  have e : ∃ t : ℤ, center x + center (-x) = t :=
    ⟨-(⌊x + 1/2⌋ + ⌊-x + 1/2⌋),by unfold center; push_cast; ring⟩
  obtain ⟨t,eq⟩ := e
  have l : (-1:ℤ) ≤ t := by exact_mod_cast (show (-1:ℝ) ≤ t by linarith)
  have u : t < (1:ℤ) := by exact_mod_cast (show (t:ℝ) < 1 by linarith)
  rcases (show t=0 ∨ t= -1 by omega) with rfl|rfl <;> norm_num at eq
  · left; linarith
  right; constructor <;> linarith

theorem center_neg_sq (x : ℝ) : center (-x)^2 = center x^2 := by
  rcases center_neg_alt x with h|⟨h,g⟩
  · rw [h,neg_sq]
  rw [g,h]

theorem centering (V : Biased.Table n k) (a : Biased.Mode k Q) (i : Fin n) :
    frac V a i = center (Biased.phaseRow V a i) := by
  simp [frac,Biased.residual,rowRound,center,sub_eq_add_neg]

end Criteria

end
end Shortest.Frequency
