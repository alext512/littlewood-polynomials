import Interpolation.Profile
import Interpolation.Local

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! The exact exponent from (18), including the order-one term,
pays for all the internal factors simultaneously at this external order. -/

variable {p : ℕ}

theorem prod_one {R : Type*} [CommMonoid R] {s : Finset ℕ} (f : ℕ → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : (∏ i ∈ s, f i) ∣ 1 := by
  simpa only [prod_const_one] using
    (prod_dvd_prod_of_dvd f (fun _ => 1) (fun i hi => (h i hi).dvd) (s:=s))

def ceiling (b d : ℕ) := if b = 0 then 0 else (b-1)/d + 1

theorem ceiling_iff {d : ℕ} (hd : 0 < d) (b z : ℕ) :
    ceiling b d ≤ z ↔ b ≤ d*z := by
  unfold ceiling
  split
  · next hb => simp [hb]
  · rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul hd,mul_comm z]
    omega

namespace Plan

variable (S : Plan)

def exponent (p : ℕ) := ceiling (S.b p) (S.q p).totient
def Y (p : ℕ) : ℤ[X] := (p : ℤ[X])^(S.exponent p) * J (S.n % S.q p)

theorem split_Q :
    S.Q = (∏ h ∈ S.m.divisors, ∏ i ∈ range S.top,
      phi (2^(i+1)*h)^S.a (2^(i+1)*h)) * (∏ h ∈ S.m.divisors, phi h ^ S.a h) := by
  simp only [Q,prod_range_succ',pow_zero,one_mul,prod_mul_distrib]

theorem local_dvd (hp : Nat.Prime p) (odd : p ≠ 2) :
    reduce (S.q p) S.Q ∣ (1-root (S.q p))^S.b p := by
  letI := domain (S.q_pos hp)
  have pres := Nat.divisors_subset_of_dvd (odd_pos S.odd).ne' (S.present hp)
  rw [S.split_Q,← prod_sdiff (f:=fun h => phi h ^ S.a h) pres,
    Nat.prod_divisors_prime_pow hp]
  simp only [map_mul,map_prod,map_pow]
  have even : (∏ h ∈ S.m.divisors, ∏ i ∈ range S.top,
      reduce (S.q p) (phi (2^(i+1)*h))^S.a (2^(i+1)*h)) ∣ 1 := by
    apply prod_one
    intro h hh
    apply isUnit_of_dvd_one
    apply prod_one
    exact fun i _ => (S.even_unit hp odd hh i).pow _
  have rest : (∏ h ∈ S.m.divisors \ (p^S.v p).divisors,
      reduce (S.q p) (phi h)^S.a h) ∣ 1 :=
    prod_one _ (fun h hh => (S.other_unit hp odd hh).pow _)
  have small : (∏ j ∈ range (S.v p + 1), reduce (S.q p) (phi (p^j))^S.a (p^j)) ∣
      (1-root (S.q p))^S.b p := by
    rw [b,← prod_pow_eq_pow_sum]
    apply prod_dvd_prod_of_dvd
    intro j hj
    rw [value,pow_mul]
    exact pow_dvd_pow_of_dvd (lower (R:=Res (S.q p)) (a:=S.v p + 1) hp (primitive (S.q_pos hp)) (mem_range.mp hj)) _
  simpa only [one_mul] using mul_dvd_mul even (mul_dvd_mul rest small)

theorem pays (hp : Nat.Prime p) (odd : p ≠ 2) :
    reduce (S.q p) S.Q ∣ (p : Res (S.q p))^S.exponent p := by
  letI := domain (S.q_pos hp)
  have fit : S.b p ≤ (S.q p).totient * S.exponent p :=
    (ceiling_iff (Nat.totient_pos.mpr (S.q_pos hp)) _ _).mp le_rfl
  refine (S.local_dvd hp odd).trans ((pow_dvd_pow _ fit).trans ?_)
  rw [pow_mul]
  exact pow_dvd_pow_of_dvd (prime_value (R:=Res (S.q p)) (a:=S.v p) hp (primitive (S.q_pos hp))) _

end Plan
end

end Interpolation
