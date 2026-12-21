import Sw.SmallFees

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
variable {p b fee : ℕ}

theorem upper_price3 (hp : Nat.Prime v.1) (le : idx v ≤ frame3.U)
    (exc : v.1 ≠ 2) (ne : v.1 ≠ 3) (o : cut3 v.2 < v.1)
    (hl : 0 < v.2) (high : r ≤ 168781724) :
    lg (v.1^frame3.outside r v) ≤ 61118 := by
  have logp := (lg_le ((Nat.le_self_pow (by omega : v.2+1 ≠ 0) v.1).trans
    (show v.1^(v.2+1) ≤ 2^18 from le))).trans (lg_bin _).le
  norm_num at logp
  have nd := Nat.totient_pos.mpr (Nat.zero_lt_of_lt (idx_gt hp))
  have g : (168781724:ℝ)*lg v.1 < 55258 * (idx v).totient := by
    have z := out3 hp exc ne o hl
    push_cast at z
    exact z
  have u := frame3.outside_size v r
  change (idx v).totient*frame3.outside r v ≤ r+18*2^17+(1+18*2)*(idx v).totient at u
  have t : (((idx v).totient:ℝ)*frame3.outside r v) ≤
      (r:ℝ)+18*2^17+(1+18*2)*(idx v).totient := by exact_mod_cast u
  have hi : (r:ℝ) ≤ 168781724 := by exact_mod_cast high
  have h := mul_le_mul_of_nonneg_right t (lg_pos v.1)
  have c := mul_le_mul_of_nonneg_right logp (Nat.cast_nonneg (idx v).totient : (0:ℝ) ≤ _)
  have b := mul_le_mul_of_nonneg_right hi (lg_pos v.1)
  rw [lg_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (idx v).totient by exact_mod_cast nd)
  linarith only [g,h,c,b,Nat.cast_nonneg (α:=ℝ) (idx v).totient]

theorem upper_prime3 (hp : Nat.Prime p) (le : p ≤ 2^18)
    (o : 42473 ≤ p) (high : r ≤ 168781724) :
    lg (p^up r p.totient) ≤ 61118 := by
  have h := later3 o hp
  have logp := (lg_le le).trans (lg_bin _).le
  norm_num at logp
  have u : (p.totient:ℝ)*up r p.totient ≤ (r:ℝ)+p.totient := by exact_mod_cast ceiling_size r p.totient
  have hi : (r:ℝ) ≤ 168781724 := by exact_mod_cast high
  have t := mul_le_mul_of_nonneg_right u (lg_pos p)
  have c := mul_le_mul_of_nonneg_right logp (Nat.cast_nonneg p.totient : (0:ℝ) ≤ _)
  have b := mul_le_mul_of_nonneg_right hi (lg_pos p)
  rw [lg_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p.totient by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  linarith only [h,t,c,b]


theorem broad (pos : 0 < p) (le : d ≤ 2^18) (a : lg p ≤ 61118) (h : 65536 ≤ fee) :
    2*denom*d*4*p ≤ small*fee := by
  have t := bound_flat (a:=51) (m:=61118) pos (b:=2*denom) (by decide) le
    (by push_cast; exact a)
  have f : 51+18+2+61118 ≤ 61181+16 := by decide
  refine t.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) f).trans ?_)
  rw [pow_add]
  exact Nat.mul_le_mul size h

end Little

end
end Shortest.Frequency
