import Arithmetic.FixedClass

/-! A finite decision rule for both tests. The mathematical formulation
uses polynomial quotients and gives no running time guarantee. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def integerRoot (m : ℕ) := Nat.find (show ∃ h : ℕ, ell m ≤ h^4 from
  ⟨m,(Nat.log_le_self _ _).trans (Nat.le_pow (by decide))⟩)

def rationalEps (m : ℕ) := 1/(16*(integerRoot m:ℚ))
def rationalMargin (m : ℕ) (u : ℚ) : ℚ := (2:ℚ)^⌈(m:ℚ)*(-1+u+rationalEps m)⌉

def orderFromList (m k : ℕ) (s : Finset ℕ) : ℤ[X] :=
  (X-1)^k * ∏ d ∈ s, cyclotomic d ℤ ^ multiplicity m k d

def searchClasses (n : ℕ) (r : Bool) (P V : ℤ[X]) (c : ℚ) : Bool :=
  decide (∃ G ∈ classList n P V, testClass n r P V G c = true)

def testList (m n k : ℕ) (r : Bool) (s : Finset ℕ) (c : ℚ) : Bool :=
  decide (0 < k ∧ k < n ∧ (k-1)*ell m < 2*m^2) &&
    searchClasses n r (orderFromList m k s) (listPoly s) c

def fullCheck (m n k : ℕ) (r inner : Bool) : Bool :=
  testList m n k r (trial m k 1 (16*integerRoot m))
    (if inner then 1-rationalMargin m (rationalEps m) else 1)

variable {m n k u v : ℕ} {a : ℝ} {c : ℚ} {r : Bool}

theorem integerRoot_eq (m : ℕ) : integerRoot m = height m := by
  have h : ∃ t : ℕ, ell m ≤ t^4 := ⟨m,(Nat.log_le_self _ _).trans (Nat.le_pow (by decide))⟩
  exact le_antisymm (Nat.find_min' h ((height_le_iff m _).mp le_rfl))
    ((height_le_iff m _).mpr (Nat.find_spec h))

theorem rationalEps_eq (m : ℕ) : rationalEps m = epsQ m := by
  rw [rationalEps,integerRoot_eq,epsQ]

theorem rationalMargin_eq (m : ℕ) (u : ℚ) : rationalMargin m u = marginQ m u := by
  rw [rationalMargin,rationalEps_eq,marginQ]

theorem order_guard (hm : 2 ≤ m) :
    (0 < k ∧ k < n ∧ (k-1)*ell m < 2*m^2) ↔ (0 < k ∧ k < n ∧ k ≤ cap m) := by
  have he := cap_le_iff hm (k-1)
  omega

theorem testList_iff (hm : 2 ≤ m) (hn : InBlock m n) (ha : Allowed m a) (hc : c ≤ 1) :
    testList m n k r (retained m k a) c = true ↔ Box m n k r a (c:ℝ) := by
  have hm' : 0 < m := by omega
  rw [testList,Bool.and_eq_true,decide_eq_true_iff,order_guard hm,searchClasses,
    decide_eq_true_iff,finite_classes hm' hn (by exact_mod_cast hc)]
  constructor
  · rintro ⟨⟨h0,hkn,hk⟩,G,hG,hg⟩
    have hp := order_monic hm' (hkn.le.trans hn.2.le)
    have he : orderFromList m k (retained m k a) = orderPoly m k :=
      (orderPoly_integer hm hk ha).symm
    rw [he] at hG hg
    exact ⟨G,hG,h0,hk,(testClass_iff hp (list_monic _) _ _ _ _).mp hg⟩
  · rintro ⟨G,hG,hg⟩
    have hl := hg.strict_order hn.pos
    have hp := order_monic hm' (hl.le.trans hn.2.le)
    rw [show orderFromList m k (retained m k a) = orderPoly m k from
      (orderPoly_integer hm hg.2.1 ha).symm]
    exact ⟨⟨hg.1,hl,hg.2.1⟩,G,hG,(testClass_iff hp (list_monic _) _ _ _ _).mpr hg.2.2⟩

theorem rational_test (hm : 2 ≤ m) (hn : InBlock m n) (hu : 0 < u) (hv : 0 < v)
    (ha : Allowed m ((u:ℝ)/v)) (hc : c ≤ 1) :
    testList m n k r (trial m k u v) c = true ↔ Box m n k r ((u:ℝ)/v) (c:ℝ) := by
  rw [trial_eq (by omega) hu hv]
  exact testList_iff hm hn ha hc

theorem outer_check (hm : 2 ≤ m) (hn : InBlock m n) :
    fullCheck m n k r false = true ↔ Outer m n k r := by
  simp only [fullCheck,integerRoot_eq,trial_full hm,Bool.false_eq_true,if_false,Outer,
    testList_iff hm hn (allowed_eps hm) (le_refl (1:ℚ)),Rat.cast_one]

theorem inner_check (hm : 2 ≤ m) (hn : InBlock m n) :
    fullCheck m n k r true = true ↔ Inner m n k r := by
  have hc : 1-marginQ m (epsQ m) ≤ 1 := sub_le_self _ (by unfold marginQ; positivity)
  simp only [fullCheck,integerRoot_eq,trial_full hm,if_true,rationalEps_eq,rationalMargin_eq,Inner,
    testList_iff hm hn (allowed_eps hm) hc,Rat.cast_sub,Rat.cast_one,marginQ_cast,epsQ_cast]

end
end Arithmetic
