import LocalXII.PricesE
import Mathlib.NumberTheory.Bertrand

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k t p j : ℕ}

theorem prime_parts (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, p^n.factorization p = n := by
  simpa only [Finsupp.prod,Nat.support_factorization] using
    Nat.factorization_prod_pow_eq_self hn.ne'

theorem covered_by (hn : 0 < n) {A : Finset ℕ} (f : ℕ → ℕ)
    (pr : ∀ p ∈ A, p.Prime) (pos : ∀ p ∈ A, 0 < f p)
    (dvd : ∀ p ∈ A, p^(f p) ∣ n) : (∏ p ∈ A, p^(f p)) ≤ n := by
  have sub : A ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨pr p hp,
      (dvd_pow_self _ (pos p hp).ne').trans (dvd p hp),hn.ne'⟩
  refine le_trans (b:=∏ p ∈ A, p^n.factorization p) ?_ ?_
  · apply prod_le_prod'
    exact fun p hp => Nat.pow_le_pow_right (pr p hp).pos
      (((pr p hp).pow_dvd_iff_le_factorization hn.ne').mp (dvd p hp))
  exact (prod_le_prod_of_subset_of_one_le' sub fun p hp _ =>
    Nat.succ_le_of_lt (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)).trans_eq (prime_parts hn)

theorem central_bound (hn : 0 < n) (ht : 0 < t)
    (h : ∀ p j, p.Prime → 256 ≤ p → 0 < j → p^j ≤ 2*t → p^j ∣ n) :
    4^t ≤ (2*t)^257*n := by
  let m := t.centralBinom
  have hm := t.centralBinom_pos
  let S := m.primeFactors
  have z (p : ℕ) (hp : p ∈ S) : 0 < m.factorization p := by
    rw [show S = m.primeFactors from rfl,← Nat.support_factorization,Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  have top (p : ℕ) : p^m.factorization p ≤ 2*t := by
    rw [show m = (2*t).choose t from rfl]
    exact Nat.pow_factorization_choose_le (by omega)
  have bound : m ≤ (2*t)^256 * n := by
    have e : (∏ p ∈ S, p^m.factorization p) = m := prime_parts hm
    rw [← prod_filter_mul_prod_filter_not S (· < 256)] at e
    refine le_trans e.symm.le (Nat.mul_le_mul ?_ ?_)
    · refine (prod_le_pow_card _ _ (2*t) fun p _ => top p).trans ?_
      apply Nat.pow_le_pow_right (by omega)
      exact (card_le_card (show S.filter (· < 256) ⊆ range 256 from
        fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
    · apply covered_by hn
      · exact fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      · exact fun p hp => z p (mem_filter.mp hp).1
      intro p hp
      obtain ⟨hp,ge⟩ := mem_filter.mp hp
      exact h p _ (Nat.prime_of_mem_primeFactors hp) (not_lt.mp ge) (z p hp) (top p)
  refine (Nat.four_pow_le_two_mul_self_mul_centralBinom t ht).trans ?_
  rw [show 257=256+1 by decide,pow_succ',mul_assoc (2*t)]
  exact Nat.mul_le_mul_left _ bound

end Spec

end
end LocalXII
