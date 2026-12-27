import Symmetry.Budget
import Mathlib.Algebra.GeomSum

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Width accounting and transport of annihilators on finite intervals. -/

variable {a b k n t : ℕ} {P Q : ℤ[X]} {R : Type} [CommRing R] {u : Seq R}

theorem delta_degree (_ha : 0 < a) : (delta a).natDegree = a := by
  simpa [delta] using natDegree_X_pow_sub_C (n := a) (r := (1:ℤ))

theorem delta_le (a : ℕ) : (delta a).natDegree ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl|h
  · simp [delta]
  · exact (delta_degree h).le

theorem delta_ne (ha : 0 < a) : delta a ≠ 0 := by
  intro h
  have E := delta_degree ha
  rw [h,natDegree_zero] at E
  omega

theorem delta_dvd (h : a ∣ b) : delta a ∣ delta b := by
  obtain ⟨q,rfl⟩ := h
  unfold delta
  rw [pow_mul]
  exact sub_one_dvd_pow_sub_one _ _

theorem delta_one (a : ℕ) : delta 1 ∣ delta a := delta_dvd (one_dvd _)

theorem dp_le (a k : ℕ) : ((delta a)^k).natDegree ≤ a*k := by
  rw [natDegree_pow,mul_comm]
  exact Nat.mul_le_mul_right _ (delta_le _)

theorem degree_of_dvd (h : P ∣ Q) (q : Q ≠ 0) : P.natDegree ≤ Q.natDegree := by
  obtain ⟨F,rfl⟩ := h
  rw [natDegree_mul (left_ne_zero_of_mul q) (right_ne_zero_of_mul q)]
  exact Nat.le_add_right _ _

theorem act_factor {i : ℕ} (d : P ∣ Q) (q : Q ≠ 0)
    (h : ∀ j, j + P.natDegree < n → act P u j = 0)
    (w : i + Q.natDegree < n) : act Q u i = 0 := by
  obtain ⟨F,rfl⟩ := d
  rw [natDegree_mul (left_ne_zero_of_mul q) (right_ne_zero_of_mul q)] at w
  rw [mul_comm,act_mul,act_congr (v := 0) (by intro j hj; apply h; omega), act_nil]
  rfl

theorem act_agree {v : Seq R} {i : ℕ} (e : ∀ j < n, u j = v j)
    (w : i+P.natDegree < n) : act P u i = act P v i := by
  apply act_congr
  intro j hj
  exact e _ (by omega)

end

end Symmetry
