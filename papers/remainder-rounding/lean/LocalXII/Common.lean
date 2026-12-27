import LocalXII.Layers

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m g : ℕ → ℕ} {D : ℕ} {A B I : ℤ[X]}

def surplus (m g : ℕ → ℕ) (s : ℕ) := m s - g s

structure Common (A B I : ℤ[X]) : Prop where
  monic : I.Monic
  input : I ∣ A
  output : I ∣ B
  greatest : ∀ Q : ℤ[X], Q ∣ A → Q ∣ B → Q ∣ I

theorem layer_parts (D : ℕ) (m g : ℕ → ℕ) :
    layers D m = layers D (shared m g) * layers D (surplus m g) := by
  rw [layers,layers,layers,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    rw [← pow_add,show shared m g i + surplus m g i = m i by unfold shared surplus; omega]

theorem surplus_coprime (D : ℕ) (m g : ℕ → ℕ) :
    IsCoprime ((layers D (surplus m g)).map (Int.castRingHom ℚ))
      ((layers D (surplus g m)).map (Int.castRingHom ℚ)) := by
  simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.prod_right
  intro j hj
  by_cases ne : i = j
  · subst j
    rcases le_total (m i) (g i) with h|h
    · rw [show surplus m g i = 0 from Nat.sub_eq_zero_of_le h,pow_zero]
      exact isCoprime_one_left
    · rw [show surplus g m i = 0 from Nat.sub_eq_zero_of_le h,pow_zero]
      exact isCoprime_one_right
  exact (cyclotomic.isCoprime_rat ne).pow

theorem common_layers (D : ℕ) (m g : ℕ → ℕ) :
    Common (layers D m) (layers D g) (layers D (shared m g)) := by
  refine ⟨layers_monic _ _,layers_dvd (fun _ _ => min_le_left _ _),
    layers_dvd (fun _ _ => min_le_right _ _),?_⟩
  intro Q a b
  have pq := isPrimitive_of_dvd (layers_monic _ _).isPrimitive a
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ pq
    (layers_monic _ _).isPrimitive).mpr
  rw [layer_parts D m g] at a
  have eq : shared g m = shared m g := by funext i; exact min_comm _ _
  rw [layer_parts D g m,eq] at b
  have h := Polynomial.map_dvd (Int.castRingHom ℚ) a
  have k := Polynomial.map_dvd (Int.castRingHom ℚ) b
  rw [Polynomial.map_mul] at h k
  obtain ⟨U,V,comb⟩ := surplus_coprime D m g
  let J := (layers D (shared m g)).map (Int.castRingHom ℚ)
  change Q.map (Int.castRingHom ℚ) ∣ J
  conv_rhs => rw [← mul_one J,← comb]
  rw [mul_add,mul_left_comm J U,mul_left_comm J V]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right k _)

theorem Common.of_input (c : Common A B I) (div : A ∣ B) (mon : A.Monic) :
    I = A :=
  eq_of_monic_of_dvd_of_natDegree_le mon c.monic (c.greatest A dvd_rfl div)
    (natDegree_le_of_dvd c.input mon.ne_zero)

end
end LocalXII
