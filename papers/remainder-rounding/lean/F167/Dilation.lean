import F167.Reversal

/-! The actual polynomial divides each of its dilations. The comparison uses all divisors. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {D n : ℕ}

theorem Supported.finite_product (h : Supported m D) :
    base m = layers D m := by
  rw [base,finprod_eq_prod_of_mulSupport_subset (s := Icc 1 D),layers]
  · refine prod_congr rfl fun s hs => if_neg (Nat.ne_of_gt (mem_Icc.mp hs).1)
  · intro s hs
    by_cases hz : s = 0
    · exact False.elim ((Function.mem_mulSupport.mp hs) (by simp [hz]))
    by_cases hu : D < s
    · exact False.elim ((Function.mem_mulSupport.mp hs) (by simp [hz,h s hu]))
    exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem layers_expand (hm : Decreasing m) (D b : ℕ) :
    layers D m ∣ expand ℤ b (layers D m) := by
  apply cyclo_prod_dvd
  intro s hs
  obtain ⟨hs0,hsD⟩ := mem_Icc.mp hs
  let z := Complex.exp (2 * Real.pi * Complex.I / s)
  have hz : IsPrimitiveRoot z s := Complex.isPrimitiveRoot_exp s (Nat.ne_of_gt hs0)
  let t := orderOf (z^b)
  have hd : t ∣ s := orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm,hz.pow_eq_one,one_pow])
  have ht := Nat.pos_of_dvd_of_pos hd hs0
  have htD : t ∈ Icc 1 D := mem_Icc.mpr ⟨ht,(Nat.le_of_dvd hs0 hd).trans hsD⟩
  have he : cyclotomic s ℤ ∣ expand ℤ b (cyclotomic t ℤ) := by
    rw [cyclo_dvd_iff hs0 hz,← eval_toC,map_expand,expand_eval,eval_toC]
    exact (cyclo_dvd_iff ht (IsPrimitiveRoot.orderOf (z^b)) _).mp dvd_rfl
  have hv : cyclotomic t ℤ ^ m t ∣ layers D m :=
    dvd_prod_of_mem (fun i => cyclotomic i ℤ ^ m i) htD
  have hu := map_dvd (expand ℤ b) hv
  rw [_root_.map_pow] at hu
  exact (pow_dvd_pow_of_dvd he _).trans ((pow_dvd_pow _ (hm t s hs0 hd)).trans hu)

theorem layers_coprime (m : ℕ → ℕ) (D : ℕ) : IsCoprime (layers D m) X := by
  apply IsCoprime.prod_left
  intro s hs
  apply IsCoprime.pow_left
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hs).1)
  have hc : IsCoprime (X^(j+1)-1 : ℤ[X]) X :=
    ⟨-1,X^j,by rw [pow_succ]; ring⟩
  exact hc.of_isCoprime_of_dvd_left (cyclotomic.dvd_X_pow_sub_one _ _)

namespace Guard
variable (h : Guard m n D)
include h

theorem product : base m = layers D m := h.cover.finite_product

theorem monic : (base m).Monic := h.product ▸ layers_monic _ _

theorem reciprocal : (base m).reverse = C ((-1:ℤ)^m 1) * base m := by
  rw [h.product]
  exact layers_reverse (by have := h.two; omega) m

theorem unit_roots : UnitRoots ((base m).map toC) := by
  rw [h.product,layers,Polynomial.map_prod]
  apply UnitRoots.prod
  intro s hs
  rw [Polynomial.map_pow,map_cyclotomic]
  exact (unit_cyclo (mem_Icc.mp hs).1).pow _

theorem mult_le {s : ℕ} (hs : s ∈ Icc 1 D) : m s ≤ D := by
  have hd : cyclotomic s ℤ ^ m s ∣ base m := by
    rw [h.product]
    exact dvd_prod_of_mem (fun i => cyclotomic i ℤ ^ m i) hs
  have ht := (natDegree_le_of_dvd hd h.monic.ne_zero).trans h.rank
  rw [natDegree_pow,natDegree_cyclotomic] at ht
  exact (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (mem_Icc.mp hs).1)).trans ht

end Guard

end
end F167
