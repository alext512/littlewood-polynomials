import Interpolation.Units

namespace Interpolation
open Finset

open Polynomial

noncomputable section

namespace Plan

variable (S : Plan) {p h : ℕ}

def v (p : ℕ) := S.m.factorization p
def q (p : ℕ) := p^(S.v p + 1)

def b (p : ℕ) := ∑ j ∈ range (S.v p + 1), Nat.totient (p^j) * S.a (p^j)

theorem b_formula (p : ℕ) :
    S.b p = S.a 1 + ∑ j ∈ range (S.v p),
      Nat.totient (p^(j+1)) * S.a (p^(j+1)) := by
  rw [b,sum_range_succ']
  simp [add_comm]

theorem q_pos (hp : Nat.Prime p) : 0 < S.q p := Nat.pow_pos hp.pos

theorem q_gt (hp : Nat.Prime p) : 1 < S.q p :=
  one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero _)

theorem odd_coprime (hp : Nat.Prime p) (odd : p ≠ 2) : Nat.Coprime p 2 :=
  hp.coprime_iff_not_dvd.mpr (fun dv => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp dv))

theorem first_missing (hp : Nat.Prime p) (odd : p ≠ 2) :
    S.q p = p^(S.n.factorization p + 1) := by
  have n2 : ¬ p ∣ 2^S.t :=
    fun d => hp.coprime_iff_not_dvd.mp (odd_coprime hp odd) (hp.dvd_of_dvd_pow d)
  rw [n,Nat.factorization_mul (pow_ne_zero _ (by decide)) (odd_pos S.odd).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd n2,Nat.zero_add]
  rfl

theorem present (hp : Nat.Prime p) : p^(S.v p) ∣ S.m :=
  (hp.pow_dvd_iff_le_factorization (odd_pos S.odd).ne').mpr le_rfl

theorem missing (hp : Nat.Prime p) (odd : p ≠ 2) (hh : h ∈ S.m.divisors) (i : ℕ) :
    ¬ S.q p ∣ 2^i*h := by
  have cop : Nat.Coprime (S.q p) (2^i) := ((odd_coprime hp odd).pow_left _).pow_right _
  exact fun e => Nat.pow_succ_factorization_not_dvd (odd_pos S.odd).ne' hp
    ((cop.dvd_of_dvd_mul_left e).trans (Nat.mem_divisors.mp hh).1)

theorem even_unit (hp : Nat.Prime p) (odd : p ≠ 2) (hh : h ∈ S.m.divisors) (i : ℕ) :
    IsUnit (reduce (S.q p) (phi (2^(i+1)*h))) := by
  have small : 0 < h := Nat.pos_of_mem_divisors hh
  apply unit_value (S.q_pos hp) (Nat.mul_pos (Nat.pow_pos (by decide)) small)
    (S.missing hp odd hh (i+1))
  intro e
  have f : 2 ∣ 2^(i+1)*h := by rw [pow_succ',mul_assoc];exact dvd_mul_right _ _
  exact odd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (f.trans e))).symm

theorem other_unit (hp : Nat.Prime p) (odd : p ≠ 2)
    (hh : h ∈ S.m.divisors \ (p^S.v p).divisors) :
    IsUnit (reduce (S.q p) (phi h)) := by
  obtain ⟨hit,miss⟩ := mem_sdiff.mp hh
  have hq : ¬ S.q p ∣ h := by simpa using S.missing hp odd hit 0
  apply unit_value (S.q_pos hp) (Nat.pos_of_mem_divisors hit) hq
  intro dv
  obtain ⟨i,le,ei⟩ := (Nat.dvd_prime_pow hp).mp dv
  have ne : i ≠ S.v p+1 := by
    rintro rfl
    exact hq (dvd_of_eq ei.symm)
  exact miss (Nat.mem_divisors.mpr ⟨(Nat.dvd_prime_pow hp).mpr ⟨i,by omega,ei⟩,
    pow_ne_zero _ hp.ne_zero⟩)

end Plan
end

end Interpolation
