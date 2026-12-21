import Arithmetic.HighDegree
import Arithmetic.RunSound
import Arithmetic.LongGrades
import Arithmetic.BinaryPoint

/-! The exact matrix dimension, computed from the retained integers alone.
The dyadic necessary condition uses the requested order. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {m n k : ℕ} {a c : ℝ} {r : Bool}

def rowNumber (m k : ℕ) (s : Finset ℕ) :=
  k + (∑ d ∈ s, multiplicity m k d * d.totient) + ∑ d ∈ s, d.totient

def fullRows (m k : ℕ) := rowNumber m k (candidates m k 1 (16*fourth m))

def possible (m n k : ℕ) := decide
  (0 < k ∧ k < n ∧ (k-1)*Nat.log 2 m < 2*m^2 ∧ 2^(Nat.log 2 k+1) ∣ n)

theorem rowNumber_eq (m k : ℕ) (s : Finset ℕ) :
    rowNumber m k s = (orderFromList m k s * listPoly s).natDegree := by
  have hx : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  have he : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  have hp : (∏ d ∈ s, cyclotomic d ℤ ^ multiplicity m k d).Monic :=
    monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _
  rw [rowNumber,natDegree_mul (orderFromList_monic _ _ _).ne_zero (list_monic _).ne_zero,
    orderFromList,natDegree_mul (hx.pow k).ne_zero hp.ne_zero,natDegree_pow,he,mul_one,
    natDegree_prod_of_monic _ _ (fun d _ => (cyclotomic.monic d ℤ).pow _),listPoly,
    natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℤ)]
  simp only [natDegree_pow,natDegree_cyclotomic]

theorem fullRows_eq (hm : 2 ≤ m) (hk : k ≤ cap m) :
    fullRows m k = (orderPoly m k * listPoly (retained m k (eps m))).natDegree := by
  rw [fullRows,candidates_eq,fourth_eq,trial_full hm,rowNumber_eq,orderFromList,
    orderPoly_integer hm hk (allowed_eps hm)]

theorem dyadic (hn : 0 < n) (h : Box m n k r a c) :
    k < binaryPart n ∧ 2^(Nat.log 2 k+1) ∣ n := by
  obtain ⟨G,hG⟩ := h
  have hq := hG.2.2.1.1.dvd
  have hd : (X-1:F₂[X])^k ∣ ones F₂ n := by
    rw [orderPoly,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
      Polynomial.map_one] at hq
    exact (dvd_mul_right _ _).trans hq
  have he := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [mul_comm] at he
  have hh : k < 2 ^ n.factorization 2 := by
    apply (binary_multiplicity (Nat.not_dvd_ordCompl Nat.prime_two hn.ne') he.symm).mp
    rw [pow_succ,← geom_sum_mul]
    exact mul_dvd_mul_right hd _
  have hd' : 2^n.factorization 2 ∣ n := ⟨_,(Nat.ordProj_mul_ordCompl_eq_self n 2).symm⟩
  exact ⟨hh,(pow_dvd_pow _ (Nat.log_lt_of_lt_pow hG.1.ne' hh)).trans hd'⟩

theorem possible_of_box (hm : 2 ≤ m) (hn : InBlock m n) (h : Box m n k r a c) :
    possible m n k = true := by
  rw [possible,decide_eq_true_iff]
  obtain ⟨h₁,h₂,h₃⟩ := (order_guard hm).mpr
    ⟨h.choose_spec.1,h.choose_spec.strict_order hn.pos,h.choose_spec.2.1⟩
  exact ⟨h₁,h₂,h₃,(dyadic hn.pos h).2⟩

theorem one_outer (hm : 2 ≤ m) (hn : InBlock m n)
    (h : possible m n 1 = true) (r : Bool) : Outer m n 1 r := by
  rw [possible,decide_eq_true_iff] at h
  obtain ⟨h₁,h₂,h₃,hd⟩ := h
  have hc := ((order_guard hm).mp ⟨h₁,h₂,h₃⟩).2.2
  apply finite_necessity (by omega) hn h₁ hc _ (eps m)
  have he : 2 ∣ n := by simpa using hd
  obtain ⟨b,hb⟩ := he
  rw [hb,two_mul]
  exact first_order _ _

theorem high_no_inner (hm : 2 ≤ m) (hn : InBlock m n) (h : n ≤ fullRows m k) :
    ¬Inner m n k r := by
  intro hi
  rw [fullRows_eq hm hi.choose_spec.2.1] at h
  have ht := sub_lt_self (1:ℝ) (margin_pos m (eps m))
  exact ht.ne (Box.saturated (by omega) hn ht.le h hi).1

end Arithmetic.Machine
