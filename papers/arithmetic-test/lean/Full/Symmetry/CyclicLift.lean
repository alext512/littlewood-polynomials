import Symmetry.Pattern
import Symmetry.Ramification

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Lift the single residue profile to the required difference ideal.
First use the factor at 1, then pass to a stride congruent to one. -/

variable {s Z : ℕ}

theorem ramification_pow (s : ℕ) :
    ∃ Q : ℤ[X], phi ∣ C ((29:ℤ)^s) - delta 1 ^ (28*s) * Q := by
  obtain ⟨Q,h⟩ := ramification
  refine ⟨Q^s,?_⟩
  rw [map_pow,pow_mul,← mul_pow]
  exact dvd_trans h (sub_dvd_pow_sub_pow _ _ _)

theorem lift_plain (s : ℕ) : ∃ T : ℤ[X], delta 1 ^ (28*s+4) ∣ T ∧
    delta 29 ∣ T - C ((29:ℤ)^s)*profile := by
  obtain ⟨Q,U,h⟩ := ramification_pow s
  obtain ⟨W,hw⟩ := profile_order
  have bal : delta 1 ∣ profile := by
    have d := dvd_trans (dvd_pow_self _ (by decide : 4 ≠ 0)) profile_order
    exact (dvd_add_left (dvd_mul_of_dvd_left (delta_one 29) repair)).mp d
  obtain ⟨B,hB⟩ := bal
  refine ⟨delta 1 ^ (28*s) * Q * (profile + delta 29 * repair),?_,?_⟩
  · rw [pow_add,hw]
    exact ⟨Q*W,by ring⟩
  · refine ⟨delta 1 ^ (28*s) * Q * repair - U * B,?_⟩
    have e : C ((29:ℤ)^s) = phi * U + delta 1 ^ (28*s) * Q := sub_eq_iff_eq_add.mp h
    rw [e,hB,← phi_mul]
    ring

theorem lift_step (s : ℕ) (z : Z%29 = 1) :
    ∃ V : ℤ[X], delta Z ^ (28*s+4) ∣ V ∧ delta 29 ∣ V-C ((29:ℤ)^s)*profile := by
  obtain ⟨T,ht,d⟩ := lift_plain s
  obtain ⟨V,hv,b⟩ := to_step z ht
  exact ⟨V,hv,by simpa only [sub_add_sub_cancel] using dvd_add b d⟩

end

end Symmetry
