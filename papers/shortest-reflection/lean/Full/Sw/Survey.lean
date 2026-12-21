import Sw.Frames
import Sw.WideLog

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 6000000

variable {s : Frame} {n k q G m : ℕ}

structure Survey (s : Frame) (k n G : ℕ) : Prop where
  lower : 1000 ≤ G
  upper : 2*G+460+1 ≤ 2^23
  length : 2^(2*G+460) ≤ n
  first : 0 < k
  degree : k ≤ 2^40
  period : s.Q ≤ 2^87
  primes : ∀ q, q ∣ s.Q → ∀ μ, Restriction (2^88) k q n G μ →
    fieldP (orders (2^88)) μ ∣ s.complete k

theorem Survey.wide (t : Survey s k n G) : 12*(2^88)^4 ≤ n :=
  le_trans (by decide : 12*(2^88)^4 ≤ 2^360)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by have := t.lower; omega : 360 ≤ 2*G+460)).trans t.length)

theorem Survey.length_two (t : Survey s k n G) : 2 ≤ n :=
  le_trans (by decide : 2 ≤ 12*(2^88)^4) t.wide

theorem Survey.log_min (t : Survey s k n G) : 1 ≤ lg n :=
  lg_two.ge.trans (lg_le t.length_two)

theorem Survey.positive (t : Survey s k n G) : 0 < lg n :=
  one_pos.trans_le t.log_min

theorem large_survey (l : 725000 ≤ k) (h : k ≤ 1028812880431)
    (pn : 2^5703028 ≤ n) : Survey frame31 k n 2851000 := by
  refine ⟨by decide,by decide,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2*2851000+460 ≤ 5703028)) pn,
    lt_of_lt_of_le (by decide) l,le_trans h (by decide),by decide,?_⟩
  have y := (lg_bin _).ge.trans (lg_le pn)
  have z : ((5703028:ℕ):ℝ) = 5703028 := by norm_num
  rw [z] at y
  intro q hq μ f
  exact Limits.dvd (s:=frame31) (first_limits l h y hq f) (by decide) (by decide)

theorem small_survey (l : 11400 ≤ k) (h : k ≤ 168781724)
    (pn : 2^61181 ≤ n) : Survey frame3 k n 30200 := by
  refine ⟨by decide,by decide,le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2*30200+460 ≤ 61181)) pn,
    lt_of_lt_of_le (by decide) l,le_trans h (by decide),by decide,?_⟩
  have y := (lg_bin _).ge.trans (lg_le pn)
  have z : ((61181:ℕ):ℝ) = 61181 := by norm_num
  rw [z] at y
  intro q hq μ f
  exact Limits.dvd (s:=frame3) (second_limits l h y hq f) (by decide) (by decide)

end
end Shortest.Frequency
