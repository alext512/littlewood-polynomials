import LeastLength.Missing

namespace LeastLength
open Finset

/-! First missing powers do not change under dyadic scaling. -/

variable {k m p B : ℕ} {x : ℝ}

theorem dyadic_part {a : ℕ} (hm : 0 < m) (odd : Odd m) :
    twoPart (2 ^ a * m) = 2 ^ a := by
  have nh : ¬2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr odd)
  rw [twoPart, Nat.factorization_mul (pow_pos (by decide : 0 < (2:ℕ)) _).ne' hm.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nh,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same, add_zero]

theorem unchanged {a : ℕ} (hm : 0 < m) (hp : Nat.Prime p) (h : 2 < p) :
    missing (2 ^ a * m) p = missing m p := by
  have c := ((Nat.coprime_primes hp Nat.prime_two).mpr h.ne').pow_right a
  have nh := hp.coprime_iff_not_dvd.mp c
  rw [missing, Nat.factorization_mul (pow_pos (by decide : 0 < (2:ℕ)) _).ne' hm.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd nh, zero_add]
  rfl

theorem scaling {a : ℕ} (k : ℕ) (hm : 0 < m) (x : ℝ) :
    ceilingLaw k (2 ^ a * m) x ↔ ceilingLaw k m x := by
  unfold ceilingLaw
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro h
  rw [unchanged hm hp h]

theorem exact_second (hk : 0 < k) (hm : 0 < m) (hb : 0 < B) :
    second k m (candidate k m) B ↔
      ceilingLaw k (candidate k m) (Real.log (candidate k m) - Real.log k + Real.log B) := by
  rw [convert_second hk (zero_lt_one.trans (candidate_gt hk hm)) hb]
  exact (scaling k hm _).symm

theorem three_big (h : 3 ≤ k) : (2*k-1)^2 < 3^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [show 2*(d+1)-1 = 2*d-1+2 by omega, pow_succ 3 d]
    have a : 5 ≤ 2*d-1 := by omega
    nlinarith [Nat.mul_le_mul_right (2*d-1) a]

/-- At every positive order the first test alone pays for the second
cutoff, even with B = 1. -/
theorem twice (hk : 0 < k) (hm : 0 < m) (test : m = forced k (candidate k m)) :
    2*k ≤ candidate k m := by
  have step : U k ≤ candidate k m := Nat.le_mul_of_pos_right _ hm
  rcases lt_or_ge k 3 with s|a
  · rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl
    · exact le_trans (by rw [U, Nat.log_one_right]; decide : 2 * 1 ≤ U 1) step
    · have a : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (by decide : 1 < 2) 1
      exact le_trans (by rw [U, a]; decide : 2 * 2 ≤ U 2) step
  apply le_of_not_gt
  intro small
  have row : (3,1) ∈ basket k (candidate k m) := by
    refine mem_filter.mpr ⟨anchor hk,?_⟩
    rw [show ph (3,1) = 2 by decide]
    exact (Nat.pow_le_pow_left (by omega : candidate k m ≤ 2*k-1) 2).trans_lt (three_big a)
  have dvd : 3 ∣ m := by
    rw [test]
    exact dvd_prod_of_mem (fun r : Row => r.1) row
  have le : 2 ≤ m := le_trans (by decide) (Nat.le_of_dvd hm dvd)
  have e : 2 * k ≤ candidate k m := by
    rw [candidate, mul_comm 2]
    exact Nat.mul_le_mul (U_gt k).le le
  exact not_lt_of_ge e small

theorem finite_exact (hk : 0 < k) (hm : 0 < m) (hb : 0 < B)
    (test : m = forced k (candidate k m)) :
    checked k m (candidate k m) B ↔
      ceilingLaw k (candidate k m) (Real.log (candidate k m) - Real.log k + Real.log B) :=
  (cut_second hk ((twice hk hm test).trans (Nat.le_mul_of_pos_left _ hb))).trans
    (exact_second hk hm hb)

end LeastLength
