import Reflection.Lengths
import Mathlib.Data.Nat.Factorization.Basic

namespace Reflection

/-- Finite content required from the dyadic and odd prime tests in §6. -/
def Tests (N lo : ℕ) :=
  ∀ n, 0 < n → n < 2*N → ∀ f, Signs n f → Vanishes n lo f →
    lo ≤ 2^(n.factorization 2)-1 ∧
    ∀ p : ℕ, p.Prime → Odd p → ∀ i : ℕ, 0 < i → p^i ∣ N → p^i ∣ n

theorem dyadic {x : ℕ} (h : 168779537 ≤ 2^x-1) : 28 ≤ x := by
  by_contra! a
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) (show x ≤ 27 by omega)
  omega

theorem combine {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (dy : N.factorization 2 ≤ n.factorization 2)
    (rest : ∀ p : ℕ, p.Prime → Odd p → ∀ i : ℕ, 0 < i → p^i ∣ N → p^i ∣ n) :
    N ∣ n := by
  apply (Nat.factorization_prime_le_iff_dvd hN.ne' hn.ne').mp
  intro p hp
  by_cases two : p = 2
  · rwa [two]
  by_cases e : N.factorization p = 0
  · omega
  apply (hp.pow_dvd_iff_le_factorization hn.ne').mp
  apply rest p hp (hp.odd_of_ne_two two) _ (by omega)
  exact (hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl

theorem Tests.compulsory {N : ℕ} (check : Tests N 168779537)
    (hN : 0 < N) (dy : N.factorization 2 = 28) : Compulsory N 168779537 := by
  intro n hn below f s o
  obtain ⟨de,rest⟩ := check n hn below f s o
  exact combine hN hn (by rw [dy]; exact dyadic de) rest

end Reflection
