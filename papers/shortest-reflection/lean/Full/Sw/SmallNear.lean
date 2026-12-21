import Sw.SmallOuter

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}

variable {p : ℕ}

theorem near_choices (lt : 42409 < p) (u : p < 42473) (hp : Nat.Prime p) :
    p=42433 ∨ p=42437 ∨ p=42443 ∨ p=42451 ∨ p=42457 ∨ p=42461 ∨ p=42463 ∨ p=42467 := by
  by_contra! h
  have f42433 : 42433 ≤ p := prev_gap (lo:=42409) (hi:=42433)
    (gap_factors [2,3,2,7,2,5,2,3,2,13,2,59,2,3,2,5,2,7,2,3,2,151,2] (by decide +kernel)) lt hp
  have f42437 : 42437 ≤ p := prev_gap (lo:=42433) (hi:=42437)
    (gap_factors [2,3,2] (by decide +kernel)) (by omega) hp
  have f42443 : 42443 ≤ p := prev_gap (lo:=42437) (hi:=42443)
    (gap_factors [2,31,2,3,2] (by decide +kernel)) (by omega) hp
  have f42451 : 42451 ≤ p := prev_gap (lo:=42443) (hi:=42451)
    (gap_factors [2,5,2,3,2,11,2] (by decide +kernel)) (by omega) hp
  have f42457 : 42457 ≤ p := prev_gap (lo:=42451) (hi:=42457)
    (gap_factors [2,3,2,5,2] (by decide +kernel)) (by omega) hp
  have f42461 : 42461 ≤ p := prev_gap (lo:=42457) (hi:=42461)
    (gap_factors [2,3,2] (by decide +kernel)) (by omega) hp
  have f42463 : 42463 ≤ p := prev_gap (lo:=42461) (hi:=42463)
    (gap_factors [2] (by decide +kernel)) (by omega) hp
  have f42467 : 42467 ≤ p := prev_gap (lo:=42463) (hi:=42467)
    (gap_factors [2,3,2] (by decide +kernel)) (by omega) hp
  have f42473 : 42473 ≤ p := prev_gap (lo:=42467) (hi:=42473)
    (gap_factors [2,7,2,3,2] (by decide +kernel)) (by omega) hp
  omega

theorem near_direct (z : v.2=0) (lt : 42409 < v.1)
    (u : v.1 < 42473) (hp : Nat.Prime v.1) :
    2*denom*v.1*4*v.1^up H (v.1-1) ≤ small*tariff v := by
  have usual := close_fee (v:=v) ⟨lt,u,z⟩
  rcases near_choices lt u hp with e|e|e|e|e|e|e|e
  · have b := two_fee (v:=v) (.inl (Prod.ext e z))
    rw [e]
    exact le_trans (by decide +kernel) (Nat.mul_le_mul smallProof.1 b)
  · have b := two_fee (v:=v) (.inr (Prod.ext e z))
    rw [e]
    exact le_trans (by decide +kernel) (Nat.mul_le_mul smallProof.1 b)
  all_goals
    rw [e]
    exact le_trans (by decide +kernel) (Nat.mul_le_mul smallProof.1 usual)

theorem outer_charge3 (hp : Nat.Prime v.1) (le : idx v ≤ frame3.U)
    (ne : v.1 ≠ 2) (o : cut3 v.2 < v.1) (e : v.1 ≠ frame3.P) :
    2*denom*idx v*4*v.1^frame3.bill H v ≤ small*tariff v := by
  rw [Frame.bill,if_neg e]
  rcases Nat.eq_zero_or_pos v.2 with z|l
  · have u : 42409 < v.1 := by rw [z] at o; exact o
    have t : idx v = v.1 := by rw [idx,z,zero_add,pow_one]
    rw [t] at le
    have y : frame3.U < v.1^2 := lt_of_lt_of_le (by decide : 2^18 < 42409^2)
      (Nat.pow_le_pow_left u.le 2)
    rw [Frame.outside,t,if_pos y,add_zero]
    rcases lt_or_ge v.1 42473 with lt|hl
    · rw [Nat.totient_prime hp]
      exact near_direct z u lt hp
    exact broad (pow_pos hp.pos _) le (upper_prime3 hp le hl (by decide)) (regular_fee _)
  exact broad (pow_pos hp.pos _) le (upper_price3 hp le ne e o l (by decide)) (regular_fee _)

end Little

end
end Shortest.Frequency
