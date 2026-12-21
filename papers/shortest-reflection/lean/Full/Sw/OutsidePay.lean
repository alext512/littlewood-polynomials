import Sw.Rate
import Sw.CutWidth

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option maxRecDepth 3000
set_option exponentiation.threshold 6000000
variable {v : Tag} {p i j d k n r a b c m : ℕ} {s : Frame}

theorem bit_cap (pos : 0 < k) (sz : lg k ≤ (d:ℝ)) : k ≤ 2^d :=
  (lg_le_iff pos (by positivity)).mp (sz.trans (lg_bin _).ge)

theorem bound_flat (bp : 0 < p)
    (hz : b ≤ 2^a) (hd : d ≤ 2^c) (L : lg p ≤ (m:ℝ)) :
    b*d*4*p ≤ 2^(a+c+2+m) := by
  rw [pow_add,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hz hd)) (bit_cap bp L)

theorem regular31 (z : 0 < p) (u : d ≤ 2^25) (l : lg p ≤ 5702939)
    (h : large ≤ n) (w : 1 ≤ a) : denom*d*4*p ≤ n*a := by
  have t := bound_flat (a:=50) (m:=5702939) z (b:=denom) (by decide) u (by push_cast; exact l)
  have f : 50+25+2+5702939 ≤ 5703028 := by decide
  exact t.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) f).trans
    (large_binary.trans (h.trans (Nat.le_mul_of_pos_right n w))))

set_option exponentiation.threshold 6000000 in
theorem nearest31 (high : r ≤ 1028812880431) (h : large ≤ n)
    (a0 : reserved ≤ a) : denom*3953393*4*3953393^up r (3953393-1) ≤ n*a := by
  have b : 10000*3953393*4*3953393^up 1028812880431 (3953393-1) ≤ 2^5703028 := by
    decide +kernel
  have l : up r (3953393-1) ≤ up 1028812880431 (3953393-1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right high _) _)
  rw [show denom = 10000*reserved from rfl,show ∀ x : ℕ, 10000*reserved*3953393*4*x =
    10000*3953393*4*x*reserved by intro x; ring]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)).trans
    (b.trans (large_binary.trans h))) a0

theorem gap_factors {lo hi : ℕ} (a : List ℕ)
    (test : ∀ i : Fin (hi-lo-1), let d := a[i.val]?.getD 0
      1 < d ∧ d < lo+1+i.val ∧ (lo+1+i.val)%d=0) :
    ∀ i : Fin (hi-lo-1), ¬Nat.Prime (lo+1+i.val) := by
  intro i h
  have g := test i
  rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero g.2.2) with e|e
  · exact g.1.ne e.symm
  exact g.2.1.ne e

theorem missing31 (hp : Nat.Prime p) (hl : 3953353 < p) :
    p=3953393 ∨ 3953437 ≤ p := by
  have a : 3953393 ≤ p := prev_gap (lo:=3953353) (hi:=3953393) (gap_factors [2,3,2,523,2,887,2,3,2,1289,2,5,2,3,2,7,2,347,2,3,2,5,2,43,2,3,2,1093,2,7,2,3,2,19,2,11,2,3,2] (by decide +kernel)) hl hp
  rcases a.eq_or_lt with e|lt
  · exact Or.inl e.symm
  exact Or.inr (prev_gap (lo:=3953393) (hi:=3953437) (gap_factors [2,5,2,3,2,31,2,17,2,3,2,5,2,389,2,3,2,7,2,37,2,3,2,13,2,1087,2,3,2,1871,2,5,2,3,2,53,2,257,2,3,2,5,2] (by decide +kernel)) lt hp)

theorem Frame.flex_member (s : Frame) (v : Tag) (a : v ∈ s.flex) :
    Nat.Prime v.1 ∧ idx v ≤ s.U ∧ (v.1=s.P → v.2 ≤ s.m) :=
  Frame.member.mp (mem_filter.mp a).1

theorem Frame.get_fresh (s : Frame) (v : Tag) (a : v ∈ s.fresh) :
    v ≠ s.endTag ∧ v ∈ s.flex := mem_erase.mp a

theorem outer_charge31 (hp : Nat.Prime v.1) (le : idx v ≤ frame31.U)
    (ne : v.1 ≠ 2) (o : cut31 v.2 < v.1) (e : v.1 ≠ frame31.P)
    (high : r ≤ 1028812880431) (h : large ≤ n) :
    denom*idx v*4*v.1^frame31.bill r v ≤ n*fee31 v := by
  rw [Frame.bill,if_neg e]
  rcases Nat.eq_zero_or_pos v.2 with z|l
  · have u : 3953353 < v.1 := by rw [z] at o; exact o
    have t : idx v = v.1 := by rw [idx,z,zero_add,pow_one]
    rw [t] at le
    have y : frame31.U < v.1^2 := lt_of_lt_of_le (by decide : 2^25 < 3953353^2)
      (Nat.pow_le_pow_left u.le 2)
    rw [Frame.outside,t,if_pos y,add_zero]
    rcases missing31 hp u with eq|lt
    · have a := fee_special (v:=v) (Or.inr (Prod.ext eq z))
      rw [Nat.totient_prime hp,eq]
      exact nearest31 high h a
    exact regular31 (pow_pos hp.pos _) le (upper_prime31 hp le lt high) h (fee_regular _)
  exact regular31 (pow_pos hp.pos _) le (upper_price31 hp le ne e o l high) h (fee_regular _)

theorem outside_can (hv : v ∈ s.flex) (e : v.1 ≠ s.P) (p : 0 < n)
    (fits : 2*s.padding r ≤ n) (cost : a*idx v*4*v.1^s.bill r v ≤ n*b) :
    CanPay s v r n a b := by
  refine ⟨n-s.padding r,1,by omega,one_pos,?_,?_⟩
  · rw [Frame.external_start hv e,zero_mul,zero_add]; omega
  rw [Frame.external_start hv e,pow_zero,pow_zero,mul_one,mul_one]
  have z := Nat.mul_le_mul_right b (show n ≤ 2*(n-s.padding r) by omega)
  rw [mul_assoc] at z
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  exact le_trans (by ring_nf; exact le_rfl) (cost.trans z)

end
end Shortest.Frequency
