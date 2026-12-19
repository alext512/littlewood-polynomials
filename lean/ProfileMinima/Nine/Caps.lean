import Nine.Projection
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card

namespace Nine
open Finset

/-! The two costs and their projections. -/

def peak (x : Vec) : ℤ := univ.sup' univ_nonempty (fun i => |x i|)
def first (x : Vec) := 9 * peak x
def mass (x : Vec) : ℤ := ∑ i, |x i|
def central (x : Vec) := |x 0| + |x 3| + |x 6|
def rightSide (x : Vec) := |x 1| + |x 4| + |x 7|
def leftSide (x : Vec) := |x 2| + |x 5| + |x 8|
def total (z : Triple) := |z 0| + |z 1| + |z 2|

theorem peak_le {x : Vec} {a : ℤ} : peak x ≤ a ↔ ∀ i, |x i| ≤ a := by
  simp [peak,sup'_le_iff]

theorem le_peak (x : Vec) (i : Fin 9) : |x i| ≤ peak x :=
  peak_le.mp le_rfl i

theorem peak_neg (x : Vec) : peak (-x) = peak x := by simp [peak]
theorem first_neg (x : Vec) : first (-x) = first x := by rw [first,peak_neg,first]
theorem mass_neg (x : Vec) : mass (-x) = mass x := by simp [mass]

theorem mass_parts (x : Vec) : mass x = central x + rightSide x + leftSide x := by
  simp [mass,central,rightSide,leftSide,Fin.sum_univ_succ]
  ring

theorem sum_abs3 (a b c : ℤ) : |a+b+c| ≤ |a|+|b|+|c| :=
  (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

theorem right_lower (x : Vec) : |proj x 1| ≤ rightSide x := sum_abs3 _ _ _
theorem left_lower (x : Vec) : |proj x 2| ≤ leftSide x := sum_abs3 _ _ _
theorem center_lower (x : Vec) : |proj x 0| ≤ central x := sum_abs3 _ _ _

theorem proj_total (x : Vec) : total (proj x) ≤ mass x := by
  rw [mass_parts,total]
  exact add_le_add (add_le_add (center_lower x) (right_lower x)) (left_lower x)

theorem proj_peak (x : Vec) (j : Fin 3) : |proj x j| ≤ 3 * peak x := by
  have h (a b c : Fin 9) : |x a+x b+x c| ≤ 3 * peak x := by
    have := sum_abs3 (x a) (x b) (x c)
    have ha := le_peak x a
    have hb := le_peak x b
    have hc := le_peak x c
    omega
  fin_cases j
  · exact h 0 3 6
  · exact h 1 4 7
  · exact h 2 5 8

theorem total_scaled {a : ℤ} (ha : 0 ≤ a) (z : Triple) :
    total (a • z) = a * total z := by
  simp [total,abs_mul,abs_of_nonneg ha,mul_add]

theorem proj_first {x : Vec} {z : Triple} {a : ℤ} (ha : 0 ≤ a)
    (e : proj x = (3*a) • z) (j : Fin 3) : a * |z j| ≤ peak x := by
  have d := proj_peak x j
  rw [e,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by omega : 0 ≤ 3*a),
    mul_assoc] at d
  omega

theorem proj_mass {x : Vec} {z : Triple} {a : ℤ} (ha : 0 ≤ a)
    (e : proj x = (3*a) • z) : 3*a*total z ≤ mass x := by
  have d := proj_total x
  rwa [e,total_scaled (by omega : 0 ≤ 3*a)] at d

end Nine
