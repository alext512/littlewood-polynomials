import SignReserve.Dilation
import SignReserve.Window
import Mathlib.Algebra.Polynomial.Reverse

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

variable {d n : ℕ} {L G : ℤ[X]} {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem rev_dvd {A B : K[X]} (dv : A ∣ B) : A.reverse ∣ B.reverse := by
  obtain ⟨Q,rfl⟩ := dv
  rw [reverse_mul_of_domain]
  exact dvd_mul_right _ _

omit [CharZero K] in
theorem rev_mul_pow (A : K[X]) (k : ℕ) : (A^k).reverse = A.reverse^k := by
  induction k with
  | zero => simp [reverse]
  | succ k ih => rw [pow_succ,reverse_mul_of_domain,ih,pow_succ]

omit [CharZero K] in
theorem reflect_mult {P : K[X]} {z : K} (nz : z ≠ 0) :
    (X-C z) ^ (P.rootMultiplicity z⁻¹) ∣ P.reverse := by
  have dv := rev_dvd (P.pow_rootMultiplicity_dvd z⁻¹)
  rw [rev_mul_pow] at dv
  apply dvd_trans _ dv
  apply pow_dvd_pow_of_dvd
  rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
  rw [dvd_iff_isRoot,IsRoot]
  simp [nz]

theorem rev_gcd [IsAlgClosed K] (h : Signed L d) (g : GcdOf L d G) :
    lifts K G ∣ (lifts K G).reverse := by
  have gn := lifts_ne K g.monic.ne_zero
  have rn := mt reverse_eq_zero.mp gn
  apply dvd_from_mult gn rn
  intro z root
  obtain ⟨nz,pos,_⟩ := g.root h root
  let s := orderOf z + orderOf z - 1
  have sp : 0 < s := by unfold s; omega
  have eq : z^s = z⁻¹ := by
    apply mul_right_cancel₀ nz
    rw [inv_mul_cancel₀ nz,← pow_succ,show s+1 = orderOf z + orderOf z by unfold s; omega,
      pow_add,pow_orderOf_eq_one,mul_one]
  have first := mult_of_dvd ((expand_ne_zero sp).mpr gn) (g.stable h K sp) z
  rw [expand_mult nz sp gn,eq] at first
  exact first.trans ((le_rootMultiplicity_iff rn).mpr (reflect_mult nz))

theorem reverse_closed (h : Signed L d) (g : GcdOf L d G) :
    lifts ℝ G ∣ (lifts ℝ G).reverse := by
  let E := AlgebraicClosure ℝ
  let f := algebraMap ℝ E
  have compat : (lifts ℝ G).map f = lifts E G := by
    unfold SignReserve.lifts
    rw [Polynomial.map_map]
    congr 1
  have mon : (lifts ℝ G).Monic := g.monic.map _
  rw [← map_dvd_map f f.injective mon,compat,reverse,← reflect_map,compat,lift_degree,
    ← lift_degree E G]
  exact rev_gcd h g

theorem reflect_dvd {R : Type} [CommRing R] [IsDomain R] {P H : R[X]}
    (recip : H ∣ H.reverse) (dv : H ∣ P) (fit : P.natDegree ≤ n) : H ∣ reflect n P := by
  by_cases zero : P = 0
  · simp [zero]
  obtain ⟨Y,rfl⟩ := dv
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp zero
  rw [natDegree_mul a b] at fit
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le fit
  rw [eq, add_assoc, reflect_mul H Y le_rfl (Nat.le_add_right _ _)]
  exact dvd_mul_of_dvd_left recip _

end
end LocalXII
