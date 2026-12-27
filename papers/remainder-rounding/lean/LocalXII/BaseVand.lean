import LocalXII.DigitsE
import Mathlib.LinearAlgebra.Vandermonde

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {u : ℕ}

def alternating (u : ℕ) : ℤ[X] :=
  (Matrix.vandermonde (fun i : Fin u => (X:ℤ[X])^(u^i.val))).det

theorem expansion (u : ℕ) :
    alternating u = ∑ σ : Arrangement u, C (Equiv.Perm.sign σ:ℤ) * X^code σ := by
  rw [alternating,← Matrix.det_transpose,Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,← pow_mul,
    prod_pow_eq_pow_sum,code]
  rw [← map_intCast (Polynomial.C : ℤ →+* ℤ[X])]
  simp

theorem present (p : 0 < u) (σ : Arrangement u) :
    (alternating u).coeff (code σ) = Equiv.Perm.sign σ := by
  rw [expansion,finset_sum_coeff,Finset.sum_eq_single σ]
  · simp
  · intro τ _ ne
    rw [coeff_C_mul_X_pow]
    simp [(code_inj p).ne ne, ((code_inj p).ne ne).symm]
  · simp

theorem absent (j : ℕ) (no : ∀ σ : Arrangement u, j ≠ code σ) :
    (alternating u).coeff j = 0 := by
  rw [expansion,finset_sum_coeff]
  apply sum_eq_zero
  intro σ _
  simp [coeff_C_mul_X_pow,no σ,(no σ).symm]

theorem thin (p : 0 < u) (j : ℕ) :
    (alternating u).coeff j = 0 ∨ (alternating u).coeff j = 1 ∨ (alternating u).coeff j = -1 := by
  by_cases h : ∃ σ : Arrangement u, j = code σ
  · obtain ⟨σ,rfl⟩ := h
    rw [present p σ]
    right
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  · exact Or.inl (absent j (not_exists.mp h))

theorem alternating_degree (p : 0 < u) : (alternating u).natDegree ≤ u^u := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  exact fun j hj => absent j fun σ => (lt_trans (code_lt p σ) hj).ne'

def pairCount (u : ℕ) := u*(u-1)/2

theorem alternating_order (u : ℕ) : (X-1:ℤ[X])^pairCount u ∣ alternating u := by
  have count : (∑ i : Fin u, (Ioi i).card) = pairCount u := by
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun i => u-1-i),sum_range_reflect (fun i => i),
      pairCount,← sum_range_id_mul_two]
    omega
  rw [alternating,Matrix.det_vandermonde,← count,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_const]
  refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  rw [← C_1,dvd_iff_isRoot,IsRoot.def]
  simp

theorem vandermonde (p : 0 < u) :
    Relation (alternating u) (pairCount u) ∧ (alternating u).natDegree ≤ u^u := by
  refine ⟨⟨?_,thin p,alternating_order u⟩,alternating_degree p⟩
  intro z
  have h := present p (Equiv.refl (Fin u))
  rw [z,coeff_zero] at h
  exact (Units.ne_zero _ h.symm)

end Spec

end
end LocalXII
