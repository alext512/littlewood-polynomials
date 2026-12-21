import Sw.OutsidePay
import Sw.InsidePay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option exponentiation.threshold 6000000
variable {v : Tag} {p i j d k n r a b c m t β W M : ℕ} {s : Frame}

theorem inside_charge31 (ne : v ≠ frame31.endTag) (le : v.2 ≤ frame31.m) (e : v.1=frame31.P)
    (u : budget31 r β) :
    10000*2^frame31.count v*v.1^frame31.bill r v ≤ (2^β*scale31)^frame31.count v := by
  have lt := lt_of_le_of_ne le (fun h => ne (Prod.ext e h))
  have ct : frame31.count v = 31^(3-v.2) := by
    have q := frame31.first_count le
    rw [show tag frame31.P v.2 = v from Prod.ext e.symm rfl] at q
    exact q
  rw [Frame.bill,if_pos e,ct,idx,e,Nat.totient_prime_pow frame31.pr (Nat.succ_pos v.2),
    Nat.succ_sub_one]
  exact scaled_cost (p:=31) (c:=1151147) (by decide)
    (by decide : 2^4 ≤ 31) (by decide : 31 ≤ 2^5)
    (table31 _ lt u 4 (.inl rfl)) (table31 _ lt u 5 (.inr rfl))

theorem pad31 (high : r ≤ 1028812880431) (h : large ≤ n) :
    100000 * frame31.padding r ≤ n := by
  have b : frame31.padding r ≤ frame31.padding 1028812880431 :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right high _)) _) _
  exact le_trans (Nat.mul_le_mul_left _ b)
    (le_trans (by decide +kernel : 100000 * frame31.padding 1028812880431 ≤ 2^122)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 122 ≤ 5703028)).trans
      (large_binary.trans h)))

theorem main_margin (dp : 100000*b ≤ n) (price : 10000*d*M ≤ 9986*n) :
    denom*d*M ≤ (n-b)*principalFee := by
  rw [denom,principalFee, mul_assoc]
  rw [mul_assoc] at price
  omega

theorem fresh_can (s : Frame) (fee : Tag → ℕ) (np : 0 < n) (kp : 0 < k)
    (pad : 2*s.padding r ≤ n) (f : s.Q*k+s.padding r ≤ n)
    (inner : ∀ v, v ≠ s.endTag → v.2 ≤ s.m → v.1=s.P →
      10000*2^s.count v*v.1^s.bill r v ≤ k^s.count v ∧ reserved ≤ fee v)
    (outer : ∀ v, Nat.Prime v.1 → idx v ≤ s.U → v.1 ≠ 2 → s.cut v.2 < v.1 → v.1 ≠ s.P →
      denom*idx v*4*v.1^s.bill r v ≤ n*fee v) :
    ∀ v ∈ s.fresh, CanPay s v r n denom (fee v) := by
  intro v hv
  obtain ⟨ne,g⟩ := Frame.get_fresh s v hv
  have t := Frame.flex_member s v g
  by_cases e : v.1=s.P
  · have c := inner v ne (t.2.2 e) e
    exact primary_can g e kp f c.1 c.2
  have b := Frame.external_one g e
  exact outside_can g e np pad (outer v t.1 t.2.1 b.1 b.2 e)

theorem invoice31 (h : large ≤ n) (a : budget31 r β)
    (w : 10000*frame31.Q*(2^β*scale31) ≤ 9986*n)
    (z : 10000*frame31.Q*M ≤ 9986*n) :
    Invoice frame31 r n denom maxFee M fee31 := by
  have high : r ≤ 1028812880431 := by rcases a with ⟨l,_⟩|⟨l,_⟩ <;> omega
  have pad := pad31 high h
  have np := lt_of_lt_of_le large_window.positive h
  refine ⟨fee_total,⟨n-frame31.padding r, by omega,by omega,?_⟩,?_⟩
  · rw [fee_end]; exact main_margin pad z
  have f : frame31.Q*(2^β*scale31)+frame31.padding r ≤ n := by
    rw [mul_assoc] at w
    omega
  refine fresh_can frame31 fee31 np (Nat.mul_pos (by positivity) (pow_pos (by decide : 0 < 31) _)) (by omega) f ?_ ?_
  · exact fun v ne l e => ⟨inside_charge31 ne l e a,fee_special (.inl e)⟩
  · exact fun v p l ne o e => outer_charge31 p l ne o e high h

end
end Shortest.Frequency
