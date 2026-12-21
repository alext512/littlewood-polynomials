import Sw.TuneFinish
import Sw.MainMatch

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]}

variable {Z : ℤ[X]} {c t : ℤ}

set_option exponentiation.threshold 6000000

theorem stride_space (l : r ≤ 2^40) (m : s.U ≤ 2^25) (w : 2^4140 ≤ n) :
    r*2^4096+2*s.U^2 < n := by
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ l) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left m _)))
  exact lt_of_lt_of_le (by decide +kernel : 2^40*2^4096+2*(2^25)^2 < (2:ℕ)^4140) w

theorem stride_pay (cost : 53+r+2*s.U^2 ≤ 4096*r) :
    denom*8*(2^r*2^(2*s.U^2)) ≤ (2^4096)^r*reserved := by
  apply (Nat.mul_le_mul_right _ (by decide : denom*8 ≤ 2^53)).trans
  rw [←pow_add,←pow_add,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (by rwa [←Nat.add_assoc])).trans
    (Nat.le_mul_of_pos_right _ (by decide))

theorem Matched.ready (a : Matched s r n denom maxFee S) (h : Admitted s n r S)
    (l : r ≤ 2^40) (m : s.U ≤ 2^25) (w : 2^4140 ≤ n)
    (cost : 53+r+2*s.U^2 ≤ 4096*r) :
    ∃ B w, Ready s r n S B w ∧ C (4:ℤ) ∣ B - a.A :=
  a.tune h (by decide) (by positivity) (stride_space l m w) (stride_pay cost)
    (by norm_num [maxFee,reserved,denom])

open Sieve

theorem tuning31 (r : ℕ) (h : 1028811986701 ≤ r) :
    53+r+2*frame31.U^2 ≤ 4096*r := by
  change 53+r+2*(2^25)^2 ≤ 4096*r
  omega

theorem tuning3 (r : ℕ) (h : 33600000 ≤ r) :
    53+r+2*frame3.U^2 ≤ 4096*r := by
  change 53+r+2*(2^18)^2 ≤ 4096*r
  omega

theorem critical_ready (lo : 1028811986701 ≤ r) (hi : r ≤ 1028812403774) :
    ∃ B w, Ready frame31 r (3*large) lead B w := by
  have p := lt_of_lt_of_le (by decide : 0 < 1028811986701) lo
  obtain ⟨a⟩ := critical_balance p hi
  have l := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 4140 ≤ 5703028)).trans large_binary
  obtain ⟨B,w,t,_⟩ := a.ready (main_admitted p hi) (hi.trans (by decide)) (by decide)
    (l.trans (Nat.le_mul_of_pos_left _ (by decide))) (tuning31 _ lo)
  exact ⟨B,w,t⟩

end
end Shortest.Frequency
