import Sw.HalfRows
import Sw.ReadJoint
import Sw.Paired
import Sw.FlipOrder

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

variable {X : Fin (m+m) → ℤ}

theorem Paired.integral (p : Paired (m+m) r A) :
    SymInt m ((-1)^r) (valuesOf A (m+m)) := by
  intro i
  have e := ((C_dvd_iff_dvd_coeff _ _).mp p) i.val
  rw [coeff_sub,flipAt,coeff_C_mul,coeff_reflect,
    revAt_le (show i.val ≤ m+m-1 by omega)] at e
  simp only [valuesOf,left_val,right_val]
  exact e

theorem twice_row (p : SymInt m σ X) (sg : σ=1 ∨ σ= -1) :
    ∀ i, 2*doubled σ (avgZ σ X) i = X i + σ*X i.rev := by
  apply halves
  · intro j
    rw [doubled_left]
    exact p.twice j
  · intro j
    rw [doubled_right,show (rightOf j).rev=leftOf j from Fin.rev_rev _ ,
      mul_left_comm 2,p.twice]
    rcases sg with rfl|rfl <;> ring

def foldTarget (m r : ℕ) (A : ℤ[X]) : Shortest.Word :=
  extendFin (doubled ((-1)^r) (avgZ ((-1)^r) (valuesOf A (m+m))))

theorem Paired.identity (p : Paired (m+m) r A) (l : A.natDegree < m+m) :
    C (2:ℤ)*poly (m+m) (foldTarget m r A) = A+flipAt (m+m-1) r A := by
  ext i
  rw [coeff_C_mul,coeff_add]
  by_cases a : i < m+m
  · rw [Obstruction.polynomial_coeff _ _ _ a,flipAt,coeff_C_mul,coeff_reflect,
      revAt_le (show i ≤ m+m-1 by omega),foldTarget,extendFin,dif_pos a]
    have g := twice_row p.integral (Reflection.sign_cases r) ⟨i,a⟩
    simp only [valuesOf,rev_val] at g
    exact g
  have w := flipAt_len (r:=r) (Nat.le_sub_one_of_lt l)
  have f : (poly (m+m) (foldTarget m r A)).natDegree < m+m :=
    poly_len (Nat.zero_lt_of_lt l)
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (poly (m+m) (foldTarget m r A)).natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : (flipAt (m+m-1) r A).natDegree < i),
    mul_zero,add_zero]

end
end Shortest.Frequency
