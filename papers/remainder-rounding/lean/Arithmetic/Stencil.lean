import Arithmetic.Profile
import Arithmetic.Trim
import Mathlib.Algebra.Polynomial.Expand

/-! A single small-coefficient polynomial valid at every stride, even when
the allowed multiplicity at a proper suborder equals the original one. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k b : ℕ} {a : ℝ} {A : ℤ[X]}

def stencil (m k : ℕ) : ℤ[X] :=
  ∏ i ∈ Icc 1 (m^5), (X^i-1)^(k+1)

theorem stencil_monic (m k : ℕ) : (stencil m k).Monic := by
  refine monic_prod_of_monic _ _ fun i hi => Monic.pow ?_ _
  simpa using monic_X_pow_sub_C (1:ℤ) (Nat.ne_of_gt (mem_Icc.mp hi).1)

theorem stencil_unit (m k : ℕ) : UnitRoots ((stencil m k).map toC) := by
  simp only [stencil,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_sub,
    map_X,Polynomial.map_one]
  exact UnitRoots.prod _ _ fun i hi => (unit_difference (mem_Icc.mp hi).1).pow _

theorem stencil_coprime (m k : ℕ) : IsCoprime (stencil m k) X := by
  apply IsCoprime.prod_left
  intro i hi
  apply IsCoprime.pow_left
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hi).1)
  exact ⟨-1,X^j,by rw [pow_succ]; ring⟩

theorem stencil_degree (hm : 64 ≤ m) (hk : k ≤ cap m) :
    (stencil m k).natDegree ≤ m^14 := by
  have hk' : k+1 ≤ m^4 := Nat.succ_le_of_lt ((hk.trans (cap_size (by omega))).trans_lt
    (Nat.pow_lt_pow_right (by omega) (by decide)))
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (m^4*m^5) ?_).trans ?_
  · intro i hi
    rw [natDegree_pow]
    apply Nat.mul_le_mul hk'
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_X_pow,natDegree_one]; simpa using (mem_Icc.mp hi).2)
  · simp only [Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]
    exact le_of_eq (by ring)

theorem stencil_contains (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a) :
    basePoly m k a ∣ stencil m k := by
  rw [← layers_base hm hk ha le_rfl]
  apply prod_dvd_prod_of_dvd
  intro i _
  exact (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one i ℤ) _).trans
    (pow_dvd_pow _ (padding_le _ _ _ _))

theorem stencil_expand (m k b : ℕ) : stencil m k ∣ expand ℤ b (stencil m k) := by
  simp only [stencil,_root_.map_prod,_root_.map_pow,_root_.map_sub,
    expand_X,_root_.map_one]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [← pow_mul,Nat.mul_comm b]
  exact pow_dvd_pow_of_dvd (pow_one_sub_dvd_pow_mul_sub_one X i b) _

structure Tiny (P A : ℤ[X]) (D : ℕ) : Prop where
  lead : A.Monic
  cst : |(A.coeff 0:ℝ)| = 1
  degree : A.natDegree ≤ D
  cost : Symmetry.Budget A (D+1)
  stretches : ∀ b, P ∣ expand ℤ b A

theorem find_tiny (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a) :
    ∃ A, Tiny (basePoly m k a) A (depth m) := by
  obtain ⟨Q,hq,hw,hs,hc⟩ := collision (stencil_monic m k) (stencil_unit m k)
    (collision_room hm.1 (stencil_degree hm.1 hk))
  obtain ⟨A,hA,hD,hsa,h0,ht⟩ := trim (stencil_coprime m k) hq hw hs hc
  refine ⟨A,hA,h0,hD,tiny_budget hD ht,?_⟩
  intro b
  exact (stencil_contains hm hk ha).trans ((stencil_expand m k b).trans (map_dvd _ hsa))

end
end Arithmetic
