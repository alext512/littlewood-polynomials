import Sw.InsideTest
import Sw.HalfRead

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

variable {A : Biased.Table (m+m) k} {W : Biased.Bias (m+m)} {Y : Fin (m+m) → ℤ}
  {a : Biased.Mode k Q}

def front {α : Type} (x : Fin (m+m) → α) : Fin m → α := fun i => x (leftOf i)
def Anti {α : Type} [Neg α] (x : Fin n → α) := ∀ j, x j.rev = -x j

theorem left_frac (i : Fin m) : frac (totalV (-1) A) a (leftOf i) =
    frac (halfV (-1) A) a i := rfl

theorem right_frac (i : Fin m) : frac (totalV (-1) A) a (rightOf i) =
    center (-Biased.phaseRow (halfV (-1) A) a i) := by
  rw [centering,totalV_wave (Or.inr rfl),doubled_right]
  norm_num

theorem full_cost (A : Biased.Table (m+m) k) (a : Biased.Mode k Q) :
    ∑ i, frac (totalV (-1) A) a i ^ 2 = 2*∑ i, frac (halfV (-1) A) a i ^ 2 := by
  rw [pair_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [left_frac,right_frac,center_neg_sq,centering,two_mul]

theorem no_ties (small : ∀ i, |frac (totalV (-1) A) a i| < Real.exp (-21000)) :
    frac (totalV (-1) A) a = doubled ((-1:ℤ):ℝ) (frac (halfV (-1) A) a) := by
  funext j
  revert j
  apply halves
  · intro i
    rw [doubled_left,left_frac]
  · intro i
    rw [doubled_right,right_frac,centering,Int.cast_neg,Int.cast_one,neg_one_mul]
    rcases center_neg_alt (Biased.phaseRow (halfV (-1) A) a i) with h|⟨h,_⟩
    · exact h
    have e := (small (leftOf i)).trans exp_small
    rw [left_frac,centering,h] at e
    linarith [neg_le_abs ((-1:ℝ)/2)]

theorem Anti.front_eq {α : Type} [Ring α] {x : Fin (m+m) → α} (e : Anti x) :
    doubled (-1) (front x) = x := by
  funext j
  revert j
  apply halves
  · intro i; rw [doubled_left]; rfl
  intro i
  rw [doubled_right,neg_one_mul,rightOf,e]; rfl

theorem Meets.half (z : Meets (totalV (-1) A) Q W Y) (p : 0 < Q) (bd : Interior W)
    (w : Anti W) (x : Anti Y) :
    Valid (halfV (-1) A) Q (front W) (front Y) := by
  intro a price
  have B : Close (frac (totalV (-1) A) a) := by
    rw [Close,full_cost]
    exact (mul_le_mul_of_nonneg_left (low_energy (w:=front W)
      (fun i => bd (leftOf i)) price) (by norm_num)).trans (by norm_num)
  obtain ⟨small,dot⟩ := z.use p a B
  refine ⟨fun i => by simpa only [left_frac] using small (leftOf i),?_⟩
  rw [no_ties small] at dot
  have ok : SymInt m (-1) Y := by
    intro i
    rw [rightOf,x (leftOf i),neg_one_mul,neg_neg,sub_self]
    exact dvd_zero _
  have l : avg (-1) W = front W := by
    funext j
    rw [avg,rightOf,w (leftOf j),front,Int.cast_neg,Int.cast_one]
    ring
  have u : avgZ (-1) Y = front Y := by
    funext j
    rw [avgZ,rightOf,x (leftOf j),front,neg_one_mul,neg_neg]
    omega
  simpa only [l,u] using avg_equal ok dot

end Criteria

end
end Shortest.Frequency
