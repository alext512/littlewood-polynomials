import Sw.PlateSix

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 600000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

open Little
variable {fee : ℕ}

theorem with_extra (hv : v ∈ s.flex) (h : Wide s v r G F)
    (pos : 0 < W) (pk : 0 < k)
    (size : s.start v*(idx v*k)+(s.padding (r+1) + W) ≤ n)
    (sep : s.padding (r+1) + W ≤ idx v*k) (hb : 0 < s.start v)
    (pay : 2*R*(idx v)*2^(s.start v-1)*2*v.1^s.bill r v ≤ W*k^s.start v*fee) :
    Nonempty (Term s v (r+1) n R fee G) := by
  have mem := (mem_filter.mp hv).1
  have hp := (Frame.member.mp mem).1
  have g : ∀ i, |F.coeff i| ≤ ((2*v.1^(s.start v+s.bill r v):ℕ):ℤ) := by
    intro i; rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; exact h.peak i
  have l := Represent.padded hp (h.len.trans_le (Nat.totient_le _)) g
  apply scaled_term (p:=v.1^s.start v) mem l (Frame.full_step hv).symm (r+1)
      (by rw [Nat.cast_pow,map_pow]; exact h.hit) pos pk (pow_pos hp.pos _) size sep hb
  rw [pow_add]
  convert Nat.mul_le_mul_right (v.1^s.start v) pay using 1 <;> ring

theorem more_width (hd : 0 < d) (eq : (b+1)*d=q) :
    0 < d*span ∧ 0 < Little.stride ∧
      b*(d*Little.stride)+(frame3.padding (H+1)+d*span) ≤ small ∧
      frame3.padding (H+1)+d*span ≤ d*Little.stride := by
  obtain ⟨p,_,j,_⟩ := stride_data
  have h : frame3.padding (H+1)+span ≤ Little.stride := by decide +kernel
  have t := Nat.mul_le_mul_left d h
  rw [Nat.mul_add] at t
  have s := Nat.le_mul_of_pos_left (frame3.padding (H+1)) hd
  have u := le_trans (Nat.add_le_add_right s _) t
  have y : (b+1)*(d*Little.stride) ≤ small := by rw [←mul_assoc,eq]; exact j
  rw [Nat.succ_mul] at y
  exact ⟨Nat.mul_pos hd p,(Nat.add_pos_right _ p).trans_le h,
    le_trans (Nat.add_le_add_left u _) y,u⟩

theorem first_five {fee : ℕ} (hv : v ∈ s.flex) (h : Wide s v H G F)
    (prime : v.1=3) (bill : Cheap (s.start v) (s.bill H v) fee)
    (hb : 0 < s.start v) (eq : (s.start v+1)*idx v=q)
    (equal : s.padding (H+1)=frame3.padding (H+1)) :
    Nonempty (Term s v (H+1) small denom fee G) := by
  obtain ⟨x,y,z,t⟩ := more_width (idx_pos (mem_filter.mp hv).1) eq
  rw [←equal] at z t
  apply with_extra hv h x y z t hb
  have a : v.1 ^ s.bill H v = 3 ^ s.bill H v := congrArg (· ^ s.bill H v) prime
  rw [a]
  exact shift_price bill _

end Refinement

end
end Shortest.Frequency
