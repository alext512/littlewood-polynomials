import Sw.SmallInner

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
def base3price (i : ℕ) := if i=5 then 65000000000000 else 10000000000

theorem cheap_at (hi : i < 6) :
    Cheap (3^(7-i)-1) (up H (3^i*2)+i*3^(7-i)) (base3price i) := by
  have t : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨12029,by decide +kernel,by decide +kernel⟩
  · exact ⟨3280,by decide +kernel,by decide +kernel⟩
  · exact ⟨850,by decide +kernel,by decide +kernel⟩
  · exact ⟨202,by decide +kernel,by decide +kernel⟩
  · exact ⟨40,by decide +kernel,by decide +kernel⟩
  · exact ⟨4,by decide +kernel,by decide +kernel⟩

theorem six (hi : i < 6) :
    let v := tag 3 i
    0 < frame3.start v ∧ (frame3.start v+1)*idx v = q ∧
    Cheap (frame3.start v) (frame3.bill H v) (base3price i) := by
  dsimp only
  have a : frame3.count (tag 3 i) = 3^(7-i) :=
    frame3.first_count (by change i ≤ 7; omega)
  rw [Frame.start,if_pos (show frame3.Free _ from Or.inl rfl),
    Frame.bill,if_pos (by rfl : (tag 3 i).1 = frame3.P),idx_tag,
    Nat.totient_prime_pow (by decide : Nat.Prime 3) (Nat.succ_pos i),
    Nat.succ_sub_one,a]
  refine ⟨?_,?_,cheap_at hi⟩
  · have g := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ 7-i)
    omega
  rw [Nat.sub_add_cancel (Nat.pow_pos (by decide)),←pow_add,show 7-i+(i+1)=8 by omega]
  rfl

theorem Cheap.more {fee price : ℕ} (a : Cheap b k price) (p : price ≤ fee) :
    Cheap b k fee := by
  obtain ⟨u,e,g⟩ := a
  exact ⟨u,e,g.trans (Nat.mul_le_mul_left _ p)⟩

theorem make_shifted {fee : ℕ} (hv : v ∈ s.flex) (h : Wide s v H G F)
    (prime : v.1=3) (bill : Cheap (s.start v) (s.bill H v) fee)
    (hb : 0 < s.start v) (eq : (s.start v+1)*idx v=q)
    (equal : s.padding H=frame3.padding H) :
    Nonempty (Term s v H small denom fee G) := by
  obtain ⟨x,y,z,t⟩ := fit_index (idx_pos (mem_filter.mp hv).1) eq
  rw [←equal] at z t
  apply shifted_wide hv h x y z t hb
  have a : v.1 ^ s.bill H v = 3 ^ s.bill H v := congrArg (· ^ s.bill H v) prime
  rw [a]
  exact shift_price bill _

end Little

end
end Shortest.Frequency
