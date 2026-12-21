import Sw.Dilation
import Symmetry.Period

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry

structure Cut (k q L : ℕ) (A : ℤ[X]) : Prop where
  top : Monic A
  unit : A.coeff 0 = 1 ∨ A.coeff 0 = -1
  width : A.natDegree < L
  budget : Budget A L
  order : delta 1 ^ k ∣ A
  cycle : delta q ∣ A
  height : ∀ i, -2 ≤ A.coeff i ∧ A.coeff i ≤ 2

variable {A : ℤ[X]} {u : Seq ℝ} {k q N : ℕ}

theorem blade (h : Stencil k N A) (p : 0 < q) (w : q ≤ N) : Cut k q (2*N) (A*delta q) := by
  have mon : Monic (delta q) := by simpa [delta] using monic_X_pow_sub_C (1:ℤ) p.ne'
  refine ⟨h.top.mul mon,?_,?_,?_,dvd_mul_of_dvd_left h.order _,dvd_mul_left _ _,?_⟩
  · have a : (A*delta q).coeff 0 = -A.coeff 0 := by
      rw [delta,mul_sub,mul_one,coeff_sub,coeff_mul_X_pow',if_neg (not_le_of_gt p),zero_sub]
    rw [a]
    have := h.unit
    omega
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [delta_degree p]
    have := h.width
    omega
  · simpa [mul_comm] using h.budget.mul (Budget.diff q)
  · intro j
    rw [delta,mul_sub,mul_one,coeff_sub,coeff_mul_X_pow']
    have := h.height j
    have := h.height (j-q)
    split <;> omega

theorem blade_exists (k q : ℕ) (p : 0 < q) (w : q ≤ 2^87) (low : k ≤ 2^40) :
    ∃ A, Cut k q (2^88) A := by
  have small : (87*k+1)*k < 2^87 := lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ low) 1) low) (by decide)
  obtain ⟨_,h⟩ := stencil rfl small
  exact ⟨_,blade h p w⟩

end
end Shortest.Frequency
