import Arithmetic.Examples
import Arithmetic.DecisionTest

/-! Exact coarse-cutoff data in §26. All candidate powers are
accounted for by the proven trial bound. -/
namespace Arithmetic.Examples
open Polynomial Finset
noncomputable section

theorem coarse_allowed {m : ℕ} (hm : 2 ≤ m) : Allowed m (7/8) :=
  ⟨(eps_le hm).trans (by norm_num),le_rfl⟩

theorem in_twelve : InBlock 3 12 := by unfold InBlock; decide
theorem in_fortyEight : InBlock 5 48 := by unfold InBlock; decide

theorem cap_twelve : 3 ≤ cap 3 := ((order_guard (m := 3) (k := 3) (n := 12)
  (by decide)).mp ⟨by decide,by decide,by have : ell 3 ≤ 3 := Nat.log_le_self _ _; omega⟩).2.2
theorem cap_fortyEight : 7 ≤ cap 5 := ((order_guard (m := 5) (k := 7) (n := 48)
  (by decide)).mp ⟨by decide,by decide,by have : ell 5 ≤ 5 := Nat.log_le_self _ _; omega⟩).2.2

theorem retained_twelve : retained 3 3 (7/8) = {2} := by
  have he := trial_eq (m := 3) (u := 7) (v := 8) (by decide) (by decide) (by decide) 3
  norm_num only [Nat.cast_ofNat] at he
  rw [← he]
  decide

theorem retained_fortyEight : retained 5 7 (7/8) = {2,3} := by
  have he := trial_eq (m := 5) (u := 7) (v := 8) (by decide) (by decide) (by decide) 7
  norm_num only [Nat.cast_ofNat] at he
  rw [← he]
  decide

theorem mult_twelve {d : ℕ} (hd : IsPrimePow d) : mult 3 3 d = 0 := by
  by_cases h : d ∈ retained 3 3 (7/8)
  · rw [retained_twelve,mem_singleton] at h
    subst d
    rw [mult_integer hd]
    decide
  · exact outside_zero (by decide) cap_twelve (coarse_allowed (by decide)) hd h

theorem mult_fortyEight {d : ℕ} (hd : IsPrimePow d) :
    mult 5 7 d = if d = 2 then 1 else 0 := by
  by_cases h : d ∈ retained 5 7 (7/8)
  · rw [retained_fortyEight,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> rw [mult_integer hd] <;> decide
  · have hn : d ≠ 2 := by rintro rfl; apply h; rw [retained_fortyEight]; simp
    rw [if_neg hn]
    exact outside_zero (by decide) cap_fortyEight (coarse_allowed (by decide)) hd h

theorem P_twelve : orderPoly 3 3 = (X-1)^3 := by
  rw [orderPoly_integer (by decide) cap_twelve (coarse_allowed (by decide)),retained_twelve]
  simp [show multiplicity 3 3 2 = 0 by decide]

theorem V_twelve : listPoly (retained 3 3 (7/8)) = X+1 := by
  simp [retained_twelve,listPoly,cyclotomic_two]

theorem P_fortyEight : orderPoly 5 7 = (X-1)^7 * (X+1) := by
  rw [orderPoly_integer (by decide) cap_fortyEight (coarse_allowed (by decide)),
    retained_fortyEight]
  simp [show multiplicity 5 7 2 = 1 by decide,show multiplicity 5 7 3 = 0 by decide,
    cyclotomic_two]

theorem V_fortyEight : listPoly (retained 5 7 (7/8)) = (X+1)*cyclotomic 3 ℤ := by
  simp [retained_fortyEight,listPoly,cyclotomic_two]

theorem PV_fortyEight :
    orderPoly 5 7 * listPoly (retained 5 7 (7/8)) = (X-1)^7*(X+1)^2*cyclotomic 3 ℤ := by
  rw [P_fortyEight,V_fortyEight]
  ring

end
end Arithmetic.Examples
