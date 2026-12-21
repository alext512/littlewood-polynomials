import Sw.BillPrimary

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Price
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R x y u l e : ℕ} {s : Frame}


open Sieve Adjustments

open Little
variable {A : ℤ[X]} {I : Finset Tag}
def last (v : Tag) : ℕ := if v=tag 3953393 0 then 700000000 else 1

theorem last_ge (v : Tag) : 1 ≤ last v := by rw [last]; split <;> decide

theorem last_check (high : r ≤ 1028812880431) (h : large ≤ n) :
    denom*3953393*4*3953393^up r (3953393-1) ≤ n*700000000 := by
  have b : denom*3953393*4*3953393^up 1028812880431 (3953393-1) ≤
      2^5703028*700000000 := by decide +kernel
  have l : up r (3953393-1) ≤ up 1028812880431 (3953393-1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right high _) _)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)).trans
    (b.trans (Nat.mul_le_mul_right _ (large_binary.trans h)))

theorem last_outer (hp : Nat.Prime v.1) (le : idx v ≤ frame31.U)
    (ne : v.1 ≠ 2) (o : cut31 v.2 < v.1) (e : v.1 ≠ frame31.P)
    (high : r ≤ 1028812880431) (h : large ≤ n) :
    denom*idx v*4*v.1^frame31.bill r v ≤ n*last v := by
  rw [Frame.bill,if_neg e]
  rcases Nat.eq_zero_or_pos v.2 with z|l
  · have u : 3953353 < v.1 := by rw [z] at o; exact o
    have t : idx v = v.1 := by rw [idx,z,zero_add,pow_one]
    rw [t] at le
    have y : frame31.U < v.1^2 := lt_of_lt_of_le (by decide : 2^25 < 3953353^2)
      (Nat.pow_le_pow_left u.le 2)
    rw [Frame.outside,t,if_pos y,add_zero]
    rcases missing31 hp u with eq|lt
    · rw [last,if_pos (show v=tag 3953393 0 from Prod.ext eq z)]
      rw [Nat.totient_prime hp,eq]
      exact last_check high h
    exact regular31 (pow_pos hp.pos _) le (upper_prime31 hp le lt high) h (last_ge _)
  exact regular31 (pow_pos hp.pos _) le (upper_price31 hp le ne e o l high) h (last_ge _)

theorem last_total (a : I.card ≤ 2^25) :
    ∑ v ∈ I, last v ≤ 740000000 := by
  have g : (∑ v ∈ I, last v) ≤
      ∑ v ∈ I, ((if v = tag 3953393 0 then 700000000 else 0)+1) := by
    refine sum_le_sum fun v _ => ?_
    unfold last
    split <;> decide
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at g
  have z := single_charge I (tag 3953393 0) 700000000
  omega

end Price

end
end Shortest.Frequency
