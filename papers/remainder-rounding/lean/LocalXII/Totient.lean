import LocalXII.InitialE

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

theorem phi_bounds (s : ℕ) :
    s ≤ 2*s.totient^2 ∧ (¬2 ∣ s → s ≤ s.totient^2) := by
  induction s using Nat.recOnPrimeCoprime with
  | h0 => simp
  | hp p i prime =>
    cases i with
    | zero => simp
    | succ i =>
      have pos : 1 ≤ p^i := Nat.succ_le_of_lt (pow_pos prime.pos _)
      have bound : p^(i+1) ≤ p^(i*2)*p := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right p (Nat.pow_le_pow_right prime.pos (by omega))
      rw [Nat.totient_prime_pow_succ prime,mul_pow,← pow_mul]
      have h := prime.two_le
      constructor
      · rw [← mul_assoc,mul_comm 2, mul_assoc]
        apply bound.trans
        apply Nat.mul_le_mul_left
        have h1 : p-1 ≥ 1 := by omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      · intro odd
        have j : p ≠ 2 := fun e => odd (e ▸ dvd_pow_self p (Nat.succ_ne_zero i))
        apply bound.trans
        apply Nat.mul_le_mul_left
        have h1 : p-1 ≥ 2 := by omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  | h a b _ _ cop ha hb =>
    rw [Nat.totient_mul cop,mul_pow]
    constructor
    · by_cases even : 2 ∣ a
      · have ho : ¬2 ∣ b := fun h => Nat.prime_two.not_dvd_one
          (cop.gcd_eq_one ▸ Nat.dvd_gcd even h : 2 ∣ 1)
        rw [← mul_assoc]
        exact Nat.mul_le_mul ha.1 (hb.2 ho)
      rw [← mul_assoc,mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul (ha.2 even) hb.1
    · intro odd
      exact Nat.mul_le_mul (ha.2 (fun h => odd (dvd_mul_of_dvd_left h _)))
        (hb.2 (fun h => odd (dvd_mul_of_dvd_right h _)))

def K (k : ℕ) := (2*k)^6

def D₀ (k : ℕ) := 4 * (K k)^3

def heavy (K d : ℕ) := K / d.totient

theorem support_heavy {s K : ℕ} (gt : 2*K^2 < s) : heavy K s = 0 := by
  apply Nat.div_eq_of_lt
  by_contra! h
  exact (not_le_of_gt gt) ((phi_bounds s).1.trans (by gcongr))

end Spec

end
end LocalXII
