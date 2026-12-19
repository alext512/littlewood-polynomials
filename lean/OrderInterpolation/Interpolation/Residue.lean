import Interpolation.Power
import Mathlib.Tactic.Ring

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! A simultaneous lift will preserve both the parity and Q.
Here we establish local solvability of that specific correction. -/

variable {p q : ℕ}

theorem periodic (hq : 1 < q) (n : ℕ) :
    reduce q (J (n % q)) = reduce q (J n) := by
  letI := domain (Nat.zero_lt_of_lt hq)
  have h := primitive (Nat.zero_lt_of_lt hq)
  have each (a : ℕ) : reduce q (J a) * (root q - 1) = root q ^ a - 1 := by
    unfold J root
    simp only [map_sum,map_pow,geom_sum_mul]
  have pow : root q ^ (n % q) = root q ^ n := by
    calc
      _ = root q ^ (n%q + q*(n/q)) := by rw [pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.ne_one hq))
  rw [each,each,pow]

theorem odd_cast {R : Type*} [CommRing R] (odd : Odd p) :
    ∃ k : R, (p : R) = 2*k + 1 := by
  obtain ⟨k,hk⟩ := odd.exists_bit1
  exact ⟨k,by rw [hk];simp⟩

theorem two_coprime {R : Type*} [CommRing R] (odd : Odd p) (e : ℕ) :
    IsCoprime (2 : R) ((p : R)^e) := by
  obtain ⟨k,hk⟩ := odd_cast (R:=R) odd
  exact IsCoprime.pow_right ⟨-k,1,by rw [hk];ring⟩

theorem odd_power {R : Type*} [CommRing R] (odd : Odd p) (e : ℕ) :
    (2 : R) ∣ (p : R)^e - 1 := by
  obtain ⟨k,hk⟩ := odd_cast (R:=R) odd
  exact Dvd.dvd.trans (show (2 : R) ∣ (p : R)-1 from ⟨k,by rw [hk,add_sub_cancel_right]⟩)
    (sub_one_dvd_pow_sub_one _ _)

namespace Plan

variable (S : Plan)

theorem prescribed (hp : Nat.Prime p) :
    reduce (S.q p) (S.Y p) =
      (p : Res (S.q p)) ^ S.exponent p * reduce (S.q p) (J S.n) := by
  rw [Y,map_mul,map_pow,map_natCast,periodic (S.q_gt hp)]

theorem correction (hp : Nat.Prime p) (odd : p ≠ 2) {H : ℤ[X]} (div : S.Q ∣ H)
    (par : (2 : ℤ[X]) ∣ H-J S.n) :
    ∃ G : ℤ[X], reduce (S.q p) (H + 2*S.Q*G) = reduce (S.q p) (S.Y p) := by
  let f := reduce (S.q p)
  have pay := S.pays hp odd
  have cop : IsCoprime (2 : Res (S.q p)) (f S.Q) :=
    (two_coprime (hp.odd_of_ne_two odd) (S.exponent p)).of_isCoprime_of_dvd_right pay
  have first : f S.Q ∣ f (S.Y p) - f H := by
    apply dvd_sub _ (map_dvd f div)
    change reduce (S.q p) S.Q ∣ reduce (S.q p) (S.Y p)
    rw [S.prescribed hp]
    exact dvd_mul_of_dvd_left pay _
  have parity : (2 : Res (S.q p)) ∣ f (S.Y p) - f H := by
    have d := map_dvd f par
    rw [map_ofNat,map_sub] at d
    have a : (2 : Res (S.q p)) ∣ f (S.Y p) - f (J S.n) := by
      change 2 ∣ reduce (S.q p) (S.Y p) - reduce (S.q p) (J S.n)
      rw [S.prescribed hp,← sub_one_mul]
      exact dvd_mul_of_dvd_left (odd_power (hp.odd_of_ne_two odd) _) _
    simpa only [sub_sub_sub_cancel_right] using dvd_sub a d
  obtain ⟨g,hg⟩ := cop.mul_dvd parity first
  obtain ⟨G,rfl⟩ := onto (S.q p) g
  refine ⟨G,?_⟩
  rw [map_add,map_mul,map_mul,map_ofNat]
  change f H + 2*f S.Q*f G = f (S.Y p)
  rw [← hg,add_sub_cancel]

end Plan
end

end Interpolation
