import LocalXII.Mix
import LocalXII.Layers

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] {n l D : ℕ} {P Q : R[X]}

/-- Taking a grade reversal preserves the ideal of a reciprocal polynomial. -/
theorem reflect_member (deg : Q.natDegree < n)
    (rc : P ∣ P.reverse) (old : P ∣ Q) : P ∣ reflect (n-1) Q := by
  by_cases zero : Q = 0
  · rw [zero,reflect_zero]; exact dvd_zero _
  obtain ⟨A,rfl⟩ := old
  obtain ⟨pn,an⟩ := mul_ne_zero_iff.mp zero
  rw [natDegree_mul pn an] at deg
  have he := reflect_mul P A (le_refl P.natDegree) (by omega : A.natDegree ≤ n-1-P.natDegree)
  rw [Nat.add_sub_of_le (by omega : P.natDegree ≤ n-1),← reverse] at he
  rw [he]
  exact dvd_mul_of_dvd_left rc _

theorem mix_member (deg : Q.natDegree < n) (rc : P ∣ P.reverse)
    (old : P ∣ Q) (mode : Option ℤ) : P ∣ mix n Q mode := by
  cases mode with
  | none => exact old
  | some _ => exact dvd_add old (dvd_mul_of_dvd_right (reflect_member deg rc old) _)

theorem layer_rc (hd : 1 ≤ D) (b : ℕ → ℕ) :
    layers D b ∣ (layers D b).reverse := by
  rw [F167.layers_reverse hd]
  exact dvd_mul_left _ _

theorem layer_rc_real (hd : 1 ≤ D) (b : ℕ → ℕ) :
    (layers D b).map toReal ∣ ((layers D b).map toReal).reverse := by
  have rc := Polynomial.map_dvd toReal (layer_rc hd b)
  rw [reverse,(layers_monic _ _).natDegree_map,reflect_map]
  exact rc

theorem mixed_match {g : ℕ → ℕ} {H J : ℤ[X]} {W U : ℝ[X]} {mode : Option ℤ}
    (hd : 1 ≤ D) (hH : H.natDegree < n) (hW : W.natDegree < n)
    (hJ : J.natDegree < n) (hU : U.natDegree < n)
    (a : law n H mode) (b : law n W mode)
    (pre : (layers D g).map toReal ∣ U-(J.map toReal - C (half mode)*(W-H.map toReal))) :
    (layers D g).map toReal ∣ (W+mix n U mode) - (H+mix n J mode).map toReal := by
  have d₁ := (natDegree_sub_le W (H.map toReal)).trans_lt
    (max_lt hW (natDegree_map_le.trans_lt hH))
  have d₂ := (natDegree_sub_le (J.map toReal) (C (half mode)*(W-H.map toReal))).trans_lt
    (max_lt (natDegree_map_le.trans_lt hJ) ((natDegree_C_mul_le _ _).trans_lt d₁))
  have q := mix_member ((natDegree_sub_le _ _).trans_lt (max_lt hU d₂))
    (layer_rc_real hd g) pre mode
  rw [mix_sub,mix_sub,(b.sub (a.map toReal)).cancel] at q
  rw [Polynomial.map_add,mix_map]
  convert q using 1
  ring

end
end LocalXII
