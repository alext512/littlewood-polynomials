import Sw.CutWidth

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option exponentiation.threshold 6000000

theorem Frame.of_cut (s : Frame) {l t r n : ℕ} (big : s.cut l ≤ 1) (inP : ∀ i < s.m, s.P ≤ s.cut i)
    (pr : 0 < r) (room : 2*s.U ≤ 2^t) (space : r+s.x*(2*s.U) < 2^t)
    (mult : (2^t * ∏ i ∈ range l, J (s.cut i)) ∣ n) (fit : r+2*s.U^2+s.U ≤ n) : Allowed s n r :=
  s.allow big inP pr room space mult fit

variable {r n : ℕ}

theorem allow31 (hr : 0 < r) (cap : r ≤ 1028812880431)
    (div : large ∣ n) (pos : 0 < n) :
    Allowed frame31 n r := by
  have fit : 2^52 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 52 ≤ 5703028)).trans (large_binary.trans (Nat.le_of_dvd pos div))
  have div' := (dvd_of_eq (large_repr J).symm).trans div

  refine frame31.of_cut (by decide : frame31.cut 11 ≤ 1) ?_ hr (by decide : 2*frame31.U ≤ 2^40)
    ?_ div' ?_
  · intro i hi
    exact le_trans (show frame31.P ≤ frame31.cut 2 by decide)
      (frame31.antitone (Nat.le_of_lt_succ hi))
  · change r+25*(2*2^25) < 2^40
    omega
  · change r+2*(2^25)^2+2^25 ≤ n
    omega

theorem allow3 (hr : 0 < r) (cap : r ≤ 168781724)
    (div : small ∣ n) (pos : 0 < n) :
    Allowed frame3 n r := by
  have fit : 2^38 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 38 ≤ 61181)).trans (small_binary.1.le.trans (Nat.le_of_dvd pos div))
  have div' := (dvd_of_eq (small_repr J).symm).trans div

  refine frame3.of_cut (by decide : frame3.cut 7 ≤ 1) ?_ hr (by decide : 2*frame3.U ≤ 2^28)
    ?_ div' ?_
  · intro i hi
    exact le_trans (show frame3.P ≤ frame3.cut 6 by decide)
      (frame3.antitone (Nat.le_of_lt_succ hi))
  · change r+18*(2*2^18) < 2^28
    omega
  · change r+2*(2^18)^2+2^18 ≤ n
    omega

end
end Shortest.Frequency
