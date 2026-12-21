import Sw.AnglesNear
import Sw.TailBits

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria
namespace Coins
open Biased Real
variable {n m k Q : ℕ} {u w : Bias n} {x y : Fin n → ℤ}
  {V : Table n k} {a : Mode k Q}

def Cleared (V : Table n k) (Q : ℕ) (w : Bias n) (x : Fin n → ℤ) : Prop :=
  ∀ a : Mode k Q, variation w (angles V a) ≤ cutoff Q →
    (∀ i, |angles V a i| < exp (-21000)) ∧ ∑ i, angles V a i*(w i-(x i:ℝ)) = 0

def core (w u : Bias n) (j : Fin n) : ℂ := Biased.centered (w j) (π*u j)

theorem term_eq (p : OddAt x) (pair : ∑ i, angles V a i*(w i-(x i:ℝ)) = 0) :
    term V w (target x) a = ∏ j, core w (angles V a) j := by
  have z (i : Fin n) : 2*(target x i:ℝ) = 1+(x i:ℝ) := by exact_mod_cast two_target p i
  simp only [term,raw_factor,core,Biased.centered,prod_mul_distrib,←cis_sum]
  rw [←mul_assoc,←cis_add]
  have e : -2*π*(∑ i, (target x i:ℝ)*angles V a i) + ∑ i, π*angles V a i =
      ∑ i, -(w i*(π*angles V a i)) := by
    rw [←sub_eq_zero,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    refine Eq.trans ?_ (show π*(∑ i, angles V a i*(w i-(x i:ℝ))) = 0 by rw [pair,mul_zero])
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by linarith only [congrArg (· * (π*angles V a i)) (z i)]
  rw [e]

theorem angle_sum (hq : NormQ Q) (h : k ≤ 168781724) (bd : Biased.bounded w)
    (tiny : ∀ i, |u i| < exp (-21000)) (lo : variation w u ≤ cutoff Q) :
    ∑ i, |(core w u i).arg| ≤ 80*cutoff Q*exp (-21000) ∧
      80*cutoff Q*exp (-21000) < 1 := by
  have p := exp_pos (-21000)
  constructor
  · have v := sum_le_sum (s:=univ) (fun i _ => (cubic_point (bd i) (tiny i)).2.2)
    rw [←mul_sum] at v
    exact v.trans (le_trans (mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ 80*exp (-21000)))
      (le_of_eq (by ring)))
  have f := mul_le_mul_of_nonneg_right (cutoff_bounds hq h).2.le p.le
  linarith [exp_small]

end Coins
end Criteria

end
end Shortest.Frequency
