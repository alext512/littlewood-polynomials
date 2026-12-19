import Obstruction.Reduction

namespace Obstruction
open Finset

/-! Literal positions grouped by their ordinary remainder. -/

open Polynomial
noncomputable section

def fiber (p n i : ℕ) := (range n).filter (fun j => j % p = i)
def size (p n i : ℕ) := (fiber p n i).card
def signed (p n : ℕ) (u : Word) (i : ℕ) := ∑ j ∈ fiber p n i, u j

variable {p r s n : ℕ} {u : Word}

theorem regroup {M : Type*} [AddCommMonoid M] (h : 0 < p) (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ range p, ∑ j ∈ fiber p n i, f j = ∑ j ∈ range n, f j :=
  sum_fiberwise_of_maps_to (g := fun j => j % p)
    (fun j _ => mem_range.mpr (Nat.mod_lt j h)) f

theorem mono_reduction (p j : ℕ) : period p ∣ (X:ℤ[X])^j - X^(j%p) := by
  have a := sub_dvd_pow_sub_pow ((X:ℤ[X])^p) 1 (j/p)
  rw [one_pow] at a
  have b := dvd_mul_of_dvd_right a ((X:ℤ[X])^(j%p))
  rw [mul_sub, ← pow_mul, ← pow_add, Nat.mod_add_div, mul_one] at b
  exact b

theorem grouped (hp : 0 < p) (n : ℕ) (u : Word) :
    period p ∣ polynomial n u - polynomial p (signed p n u) := by
  rw [polynomial, polynomial, ← regroup hp n, ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [signed, map_sum, sum_mul, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  rw [← mul_sub, ← (mem_filter.mp hj).2]
  exact dvd_mul_of_dvd_right (mono_reduction p j) _

theorem representative {P : ℤ[X]} (lt : P.degree < p) : polynomial p P.coeff = P := by
  ext i
  rcases lt_or_ge i p with l|u
  · exact polynomial_coeff p P.coeff i l
  have le : (p : WithBot ℕ) ≤ i := WithBot.coe_le_coe.mpr u
  rw [coeff_eq_zero_of_degree_lt ((deg_lt _ _).trans_le le),
    coeff_eq_zero_of_degree_lt (lt.trans_le le)]

theorem quotient (hp : Nat.Prime p) (hr : 0 < r) (le : r ≤ p)
    (o : Order n u ((p-1)*s+r)) :
    ∃ z : Word, (∀ i < p, signed p n u i = (p:ℤ)^s * z i) ∧
      ∀ t < r, (p:ℤ) ∣ column p z t := by
  obtain ⟨V,hV⟩ := o.cyclic hp hr
  let R := (D^r * V) %ₘ period p
  have hmon := period_monic hp.pos
  have sm : polynomial p (signed p n u) = C ((p:ℤ)^s) * R := by
    have e := (modByMonic_eq_of_dvd_sub hmon (grouped hp.pos n u)).symm.trans
      (modByMonic_eq_of_dvd_sub hmon hV)
    rw [(modByMonic_eq_self_iff hmon).mpr (by rw [period_degree hp.pos]; exact deg_lt _ _),
      scale_mod hp.pos] at e
    exact e
  refine ⟨R.coeff,?_,?_⟩
  · intro i hi
    have eq := congrArg (fun P : ℤ[X] => P.coeff i) sm
    simpa only [polynomial_coeff p _ i hi, coeff_C_mul] using eq
  · intro t ht
    have lt : R.degree < p :=
      (degree_modByMonic_lt _ hmon).trans_eq (period_degree hp.pos)
    rw [← expand_column, representative lt]
    have a := X_pow_dvd_iff.mp (low_remainder hp le V) t ht
    change ((expandAtOne R).map (Int.castRingHom (ZMod p))).coeff t = 0 at a
    rw [coeff_map] at a
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp a

end

end Obstruction
