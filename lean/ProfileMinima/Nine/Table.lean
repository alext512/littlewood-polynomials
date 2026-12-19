import Nine.Lower
import Nine.Witness

namespace Nine
open Finset

/-! The cost of the same reflected profile for the two objectives. -/

variable {g : ℕ} {r : Remainder}

theorem slopes : ∀ r i, |band r i| ≤ height r := by decide +kernel

theorem at_three : ∀ r c i, |3*band r i + row r c i| ≤ 3*height r + C r c := by
  decide +kernel

theorem raise_bound {u b v h a : ℤ} (hu : 3 ≤ u) (s : |b| ≤ h)
    (e : |3*b + v| ≤ 3*h + a) : |u*b + v| ≤ u*h + a := by
  have t := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr hu)
  calc
    |u*b + v| = |(u-3)*b + (3*b+v)| := by congr 1; ring
    _ ≤ |(u-3)*b| + |3*b+v| := abs_add_le _ _
    _ ≤ (u-3)*h + (3*h+a) := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
      exact add_le_add t e
    _ = _ := by ring

theorem table_first (g : ℕ) (r : Remainder) (c : Column) :
    first (build g r (row r c)) = firstValue g r (C r c) := by
  refine le_antisymm ?_ ?_
  · suffices peak (build g r (row r c)) ≤ scale g r * height r + power g * C r c by
      unfold first firstValue
      omega
    rw [peak_le]
    intro i
    have e := raise_bound ((show 3 ≤ unitCost 0 r by fin_cases r <;> decide).trans (initial_unit g r)) (slopes r i) (at_three r c i)
    simp only [build,Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_mul,abs_of_pos (power_pos g)]
    simpa only [scale,mul_add,mul_assoc] using mul_le_mul_of_nonneg_left e (power_pos g).le
  · rw [← (table_costs r c).1]
    exact first_lower _ _ _

theorem side_costs (g : ℕ) (e : oddRow r) (c : Column) :
    rightSide (build g r (row r c)) = 3*scale g r ∧
    leftSide (build g r (row r c)) = 3*scale g r := by
  let x := build g r (row r c)
  have bd (i : Fin 9) : -unitCost g r ≤ row r c i ∧ row r c i ≤ unitCost g r := by
    have k := abs_le.mp (small_row r c i)
    have t : 6 ≤ unitCost g r := by
      refine le_trans ?_ (initial_unit g r)
      revert e
      fin_cases r <;> decide
    omega
  have p (i : Fin 9) (a : band r i = 1) : |x i| = x i := by
    apply abs_of_nonneg
    simp only [x,build,Pi.smul_apply,Pi.add_apply,smul_eq_mul,a,mul_one]
    exact mul_nonneg (power_pos _).le (by have := bd i; omega)
  have n (i : Fin 9) (a : band r i = -1) : |x i| = -x i := by
    apply abs_of_nonpos
    simp only [x,build,Pi.smul_apply,Pi.add_apply,smul_eq_mul,a,mul_neg_one]
    exact mul_nonpos_of_nonneg_of_nonpos (power_pos _).le (by have := bd i; omega)
  have hx : proj x = target g r := build_proj _ _ (row_flat _ _)
  have b : x 1 + x 4 + x 7 = 3*scale g r := by
    change proj x 1 = _
    simp [hx,target,shape,e]
  have d : x 2 + x 5 + x 8 = -(3*scale g r) := by
    change proj x 2 = _
    simp [hx,target,shape,e]
  change rightSide x = _ ∧ leftSide x = _
  rw [rightSide,leftSide,p 1 (by simp [band,e]),p 4 (by simp [band,e]),p 7 (by simp [band,e]),
    n 2 (by simp [band,e]),n 5 (by simp [band,e]),n 8 (by simp [band,e])]
  omega

theorem table_mass (g : ℕ) (u : relevant r) (c : Column) :
    mass (build g r (row r c)) = massValue g r (D c) := by
  have t := relevant_odd u
  obtain ⟨a,b⟩ := side_costs g t c
  rw [mass_parts,a,b,central_build g t,(table_costs r c).2 u,massValue]
  ring

end Nine
