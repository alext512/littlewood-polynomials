import Sw.Assemble
import Mathlib.Algebra.Polynomial.Reverse

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

theorem mirror_twice (n : ℕ) (F : ℤ[X]) : reflect n (reflect n F) = F := by
  ext i
  rw [coeff_reflect,coeff_reflect,revAt_invol]

theorem mirror_len (h : F.natDegree ≤ n) : (reflect n F).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_reflect,revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)]

theorem mirror_product (h : (F*G).natDegree ≤ n) (p : F ≠ 0) :
    reflect n (F*G) = F.reverse * reflect (n-F.natDegree) G := by
  by_cases q : G=0
  · rw [q,mul_zero,reflect_zero,reflect_zero,mul_zero]
  rw [natDegree_mul p q] at h
  have a : F.natDegree+(n-F.natDegree)=n := by omega
  have e := reflect_mul F G le_rfl (show G.natDegree ≤ n-F.natDegree by omega)
  rw [a] at e
  exact e

theorem mirror_div (h : F ∣ G) (l : G.natDegree ≤ n) (p : F ≠ 0)
    (w : F ∣ F.reverse) : F ∣ reflect n G := by
  obtain ⟨A,rfl⟩ := h
  rw [mirror_product l p]
  exact dvd_mul_of_dvd_left w _

theorem flip_power (q : ℕ) :
    ((X:ℤ[X])^q-1).reverse = - (X^q-1) := by
  have h : ((X:ℤ[X])^q-1).natDegree = q := by
    simpa using natDegree_X_pow_sub_C (n:=q) (r:=(1:ℤ))
  unfold reverse
  rw [h,reflect_sub,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]
  have z : reflect q (1:ℤ[X]) = X^q := by simp
  rw [z,neg_sub]

theorem cycle_ne (h : 0 < q) : (X:ℤ[X])^q-1 ≠ 0 := by
  simpa using (monic_X_pow_sub_C (1:ℤ) h.ne').ne_zero

theorem flip_factor (p : v.1.Prime) : (factor v).reverse = factor v := by
  have eq := phi_factor p v.2
  have x := congrArg reverse eq
  rw [reverse_mul_of_domain,flip_power,flip_power,←eq,←neg_mul] at x
  exact mul_left_cancel₀ (neg_ne_zero.mpr (cycle_ne (pow_pos p.pos v.2))) x

end
end Shortest.Frequency
