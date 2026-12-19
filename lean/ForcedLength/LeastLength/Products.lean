import LeastLength.Cost

namespace LeastLength
open Finset

/-! One copy of the prime for each distinct exponent. No downward
closure is needed for the compulsory-divisor implication. -/

variable {s : Finset Row} {p a n : ℕ}

def fiber (s : Finset Row) (p : ℕ) := s.filter (fun r => r.1 = p)

theorem factor_count (h : ∀ i ∈ s, Valid i) (p : ℕ) :
    (factors s).factorization p = (fiber s p).card := by
  rw [factors, Nat.factorization_prod (fun i hi => (h i hi).pos.ne'),
    Finsupp.finset_sum_apply, fiber, card_filter]
  apply sum_congr rfl
  intro i hi
  rw [(h i hi).1.factorization, Finsupp.single_apply]

theorem factors_dvd (hn : 0 < n) (hv : ∀ i ∈ s, Valid i)
    (hd : ∀ i ∈ s, power i ∣ n) : factors s ∣ n := by
  apply (Nat.factorization_le_iff_dvd (factors_pos hv).ne' hn.ne').mp
  intro p
  rw [factor_count hv]
  have h : (fiber s p).card ≤ (Icc 1 (n.factorization p)).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro r hr
      obtain ⟨hi,eq⟩ := mem_filter.mp hr
      rw [mem_Icc, ← eq]
      exact ⟨(hv _ hi).2.2, ((hv _ hi).1.pow_dvd_iff_le_factorization hn.ne').mp (hd _ hi)⟩
    · intro r hr t ht e
      exact Prod.ext ((mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm) e
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h

theorem factors_odd (hv : ∀ i ∈ s, Valid i) : Odd (factors s) := by
  apply Nat.coprime_two_left.mp
  apply Nat.Coprime.prod_right
  intro i hi
  exact (Nat.coprime_primes Nat.prime_two (hv _ hi).1).mpr (hv _ hi).2.1.ne

/-- All rows for exponents one through a suffice for the whole power. -/
theorem whole_power (hv : ∀ i ∈ s, Valid i) (hp : Nat.Prime p)
    (h : ∀ b, 0 < b → b ≤ a → (p,b) ∈ s) : p ^ a ∣ factors s := by
  apply (hp.pow_dvd_iff_le_factorization (factors_pos hv).ne').mpr
  rw [factor_count hv]
  have c : (Icc 1 a).card ≤ (fiber s p).card := by
    apply card_le_card_of_injOn (fun b => (p,b))
    · intro b hb
      exact mem_filter.mpr ⟨h b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2,rfl⟩
    · intro b _ c _ e
      exact congrArg Prod.snd e
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using c

end LeastLength
