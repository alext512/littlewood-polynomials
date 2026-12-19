import Nine.Parities

namespace Nine
open Finset

/-! A deviation from the leading projection is too expensive, even
without reflection, provided the correction is below the initial unit. -/

variable {g : ℕ} {r : Remainder} {c : Column} {d : Fin 9} {x : Vec} {C : ℤ}

def firstValue (g : ℕ) (r : Remainder) (C : ℤ) :=
  9 * (scale g r * height r + power g * C)
def massValue (g : ℕ) (r : Remainder) (D : ℤ) :=
  6 * scale g r + power g * D

theorem initial_unit (g : ℕ) (r : Remainder) : unitCost 0 r ≤ unitCost g r := by
  unfold unitCost
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem cheaper (g : ℕ) (r : Remainder) (b : C < unitCost 0 r) : power g * C < scale g r :=
  mul_lt_mul_of_pos_left (b.trans_le (initial_unit g r)) (power_pos _)

theorem signs_odd {z : Triple} (h : sum3 z = 0)
    (p : z 0%2 = 0 ∧ z 1%2 = 1 ∧ z 2%2 = 1)
    (b : |z 0| ≤ 1 ∧ |z 1| ≤ 1 ∧ |z 2| ≤ 1) :
    z = ![0,1,-1] ∨ z = -![0,1,-1] := by
  simp only [abs_le] at b
  unfold sum3 at h
  rcases (by omega : z 1 = 1 ∨ z 1 = -1) with a|a
  · left; funext i; fin_cases i <;> simp <;> omega
  · right; funext i; fin_cases i <;> simp <;> omega

theorem signs_even {z : Triple} (h : sum3 z = 0)
    (p : z 0%2 = 0 ∧ z 1%2 = 1 ∧ z 2%2 = 1)
    (b : |z 0| ≤ 2 ∧ |z 1| ≤ 2 ∧ |z 2| ≤ 2) (m : SameThree z) :
    z = ![-2,1,1] ∨ z = -![-2,1,1] := by
  simp only [abs_le] at b
  unfold sum3 at h
  unfold SameThree at m
  rcases (by omega : z 1 = 1 ∨ z 1 = -1) with a|a
  · left; funext i; fin_cases i <;> simp <;> omega
  · right; funext i; fin_cases i <;> simp <;> omega

theorem close_first (m : member c d) (h : Profile g r d x)
    (b : C < unitCost 0 r) (hx : first x ≤ firstValue g r C) :
    proj x = target g r ∨ proj x = -target g r := by
  obtain ⟨z,hz,a,e⟩ := projection h.power
  have p := h.project_odd m e
  have le (i : Fin 3) : |z i| ≤ height r := by
    have d := proj_first (scale_pos g r).le e i
    have t := cheaper g r b
    unfold first firstValue at hx
    by_contra! h'
    have cc := mul_le_mul_of_nonneg_left (show height r+1 ≤ |z i| by omega) (scale_pos g r).le
    rw [mul_add,mul_one] at cc
    omega
  have s : z = shape r ∨ z = -shape r := by
    have k := And.intro (le 0) (And.intro (le 1) (le 2))
    unfold height at k
    unfold shape
    split
    · rename_i hodd
      rw [if_pos hodd] at k
      exact signs_odd hz p k
    · rename_i hev
      rw [if_neg hev] at k
      exact signs_even hz p k (a hev)
  rw [e,target]
  rcases s with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (smul_neg _ _)

theorem close_mass (m : member c d) (h : Profile g r d x)
    (odd : oddRow r) (b : C < unitCost 0 r) (hx : mass x ≤ massValue g r C) :
    proj x = target g r ∨ proj x = -target g r := by
  obtain ⟨z,hz,-,e⟩ := projection h.power
  have p := h.project_odd m e
  have le : total z ≤ 2 := by
    have d := proj_mass (scale_pos g r).le e
    have t := cheaper g r b
    unfold massValue at hx
    by_contra! h'
    have hs := scale_pos g r
    have cc := mul_le_mul_of_nonneg_left (show 3 ≤ total z by omega) (by omega : 0 ≤ 3*scale g r)
    omega
  have s : z = shape r ∨ z = -shape r := by
    rw [shape,if_pos odd]
    apply signs_odd hz p
    have a1 := le_abs_self (z 1)
    have a2 := le_abs_self (z 2)
    have a3 := neg_le_abs (z 1)
    have a4 := neg_le_abs (z 2)
    have a5 := abs_nonneg (z 0)
    unfold total at le
    omega
  rw [e,target]
  rcases s with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (smul_neg _ _)

end Nine
