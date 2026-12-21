import Arithmetic.Period
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The exact binary multiplicity obstruction at one. Compare this with
the multiplicity at any odd prime dividing the length. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m k n d p t a : ℕ} {s : Finset ℕ} {P Q : F₂[X]}

theorem first_irred : Irreducible (X-1:F₂[X]) := by
  simpa using irreducible_X_sub_C (1:F₂)

theorem odd_ones (ht : ¬2 ∣ t) : IsCoprime (X-1:F₂[X]) (ones F₂ t) := by
  rw [first_irred.coprime_iff_not_dvd,← C_1,dvd_iff_isRoot,IsRoot.def]
  simpa only [ones,eval_finset_sum,eval_pow,eval_X,one_pow,sum_const,card_range,nsmul_one]
    using mt (ZMod.natCast_zmod_eq_zero_iff_dvd t 2).mp ht

theorem binary_multiplicity (ht : ¬2 ∣ t) (hn : n = t * 2^a) :
    (X-1:F₂[X])^k ∣ X^n-1 ↔ k ≤ 2^a := by
  rw [hn,← binary_diff,← geom_sum_mul,mul_pow]
  constructor
  · intro h
    have hh := (odd_ones ht).pow.dvd_of_dvd_mul_left h
    exact (pow_dvd_pow_iff first_irred.ne_zero first_irred.not_isUnit).mp hh
  · intro h
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _

theorem Roster.binary_length (hs : Roster m k s) (ht : ¬2 ∣ t) (hn : n = t * 2^a)
    (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) : k < 2^a := by
  have hd : (X-1:F₂[X])^k ∣ ones F₂ n := by
    rw [hs.order,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
      Polynomial.map_one] at hq
    exact (dvd_mul_right _ _).trans hq
  apply (binary_multiplicity ht hn).mp
  rw [pow_succ,← geom_sum_mul]
  exact mul_dvd_mul_right hd _

theorem odd_prime_coprime (hp : p.Prime) (ho : ¬2 ∣ p) :
    IsCoprime (cyclotomic p F₂) (X-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [cyclotomic_prime]
  exact (odd_ones ho).symm

theorem odd_prime_power (hp : p.Prime) (ho : ¬2 ∣ p) (hn : n = t * 2^a)
    (h : p ∣ n) : cyclotomic p F₂ ^ (2^a) ∣ ones F₂ n := by
  have ht : p ∣ t := by
    rw [hn] at h
    rcases hp.dvd_mul.mp h with hh|hh
    · exact hh
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)
      exact (ho (by rw [he])).elim
  apply (odd_prime_coprime hp ho).pow_left.dvd_of_dvd_mul_right
  rw [ones,geom_sum_mul,hn,← binary_diff]
  exact pow_dvd_pow_of_dvd ((cyclotomic.dvd_X_pow_sub_one _ _).trans (diff_dvd ht)) _

theorem Roster.odd_prime (hs : Roster m k s) (hn : 0 < n) (hp : p.Prime) (ho : ¬2 ∣ p)
    (h : p ∣ n) (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    cyclotomic p F₂ ^ (mult m k p + 1) ∣ ones F₂ n := by
  obtain ⟨a,t,ht,hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  rw [mul_comm] at hN
  exact (pow_dvd_pow _ ((mult_le m k p).trans_lt (hs.binary_length ht hN hq))).trans
    (odd_prime_power hp ho hN h)

end
end Arithmetic
