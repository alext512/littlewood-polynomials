import Symmetry.OddLift
import Obstruction.Reduction

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! This bounded representative avoids any reliance on the values of
the extended integer sequence outside the original word. -/

variable {n s k Z : ℕ} {H : ℤ[X]}

theorem bit_width {R : ℤ[X]} (z : 0 < Z) (wid : k*Z + 29 ≤ n) :
    (R %ₘ (delta Z ^ k * delta 29)).degree < n := by
  have a : Monic (delta Z) := by simpa [delta] using monic_X_pow_sub_C (1:ℤ) z.ne'
  have b : Monic (delta 29) := by
    simpa [delta] using monic_X_pow_sub_C (1:ℤ) (by decide : 29 ≠ 0)
  refine (degree_modByMonic_lt R ((a.pow k).mul b)).trans_le ?_
  apply degree_le_of_natDegree_le
  apply natDegree_mul_le.trans
  rw [natDegree_pow, delta_degree z, delta_degree (by decide : 0 < 29)]
  exact wid

theorem block_degree (n : ℕ) : (block 1 n).degree < n := by
  simpa [Obstruction.polynomial,block] using Obstruction.deg_lt n (fun _ => 1)

theorem Matched.bounded (h : Matched n s k Z H) (z : 0 < Z)
    (wid : k*Z + 29 ≤ n) : ∃ V, Matched n s k Z V ∧ V.natDegree < n := by
  obtain ⟨R,r⟩ := h.odd
  let Q := delta Z ^ k * delta 29
  let V := block 1 n - C 2 * (R %ₘ Q)
  have a : Monic (delta Z) := by simpa [delta] using monic_X_pow_sub_C (1:ℤ) z.ne'
  have b : Monic (delta 29) := by
    simpa [delta] using monic_X_pow_sub_C (1:ℤ) (by decide : 29 ≠ 0)
  have e : V - H = Q * (C 2 * (R /ₘ Q)) := by
    unfold V
    have d : block 1 n = C 2 * R + H := sub_eq_iff_eq_add.mp r
    rw [d,modByMonic_eq_sub_mul_div _ (show Monic Q from (a.pow k).mul b)]
    ring
  refine ⟨V,⟨?_,?_,?_⟩,?_⟩
  · have u : delta Z ^ k ∣ V - H := by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact (dvd_sub_left h.ideal).mp u
  · rw [← sub_add_sub_cancel V H]
    apply dvd_add _ h.cycle
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · unfold V
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  · have p : V.degree < n := by
      apply lt_of_le_of_lt (degree_sub_le _ _)
      exact max_lt (block_degree _) ((Obstruction.deg_mul _ _).trans_lt (bit_width z wid))
    by_cases eq : V = 0
    · rw [eq,natDegree_zero]; omega
    exact (natDegree_lt_iff_degree_lt eq).mpr p

end

end Symmetry
