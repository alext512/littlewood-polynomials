import Sw.Fees

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k n r a b c m : ℕ} {s : Frame}

theorem ceiling_size (k d : ℕ) : d*up k d ≤ k+d := by
  rw [up,mul_comm]
  exact (Nat.div_mul_le_self (k+d-1) d).trans (Nat.sub_le _ _)

theorem Frame.outside_size (s : Frame) (v : Tag) (r : ℕ) :
    (idx v).totient * s.outside r v ≤
      r+s.x*s.cap+(1+s.x*2)*(idx v).totient := by
  let d := (idx v).totient
  have l := ceiling_size r d
  have u := Nat.mul_le_mul_left s.x (ceiling_size s.cap d)
  have f : (if s.U < v.1^2 then 0 else s.x*(up s.cap d+1)) ≤ s.x*(up s.cap d+1) := by
    split <;> simp
  calc
    _ ≤ d*(up r d+s.x*(up s.cap d+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left f _)
    _ = d*up r d+s.x*(d*up s.cap d)+s.x*d := by ring
    _ ≤ (r+d)+s.x*(s.cap+d)+s.x*d := Nat.add_le_add_right (Nat.add_le_add l u) _
    _ = _ := by unfold d; ring

theorem upper_price31 (hp : Nat.Prime v.1) (le : idx v ≤ frame31.U)
    (exc : v.1 ≠ 2) (ne : v.1 ≠ 31) (o : cut31 v.2 < v.1)
    (hl : 0 < v.2) (high : r ≤ 1028812880431) :
    lg (v.1^frame31.outside r v) ≤ 5702939 := by
  have logp := (lg_le ((Nat.le_self_pow (by omega : v.2+1 ≠ 0) v.1).trans
    (show v.1^(v.2+1) ≤ 2^25 from le))).trans (lg_bin _).le
  norm_num at logp
  have nd := Nat.totient_pos.mpr (Nat.zero_lt_of_lt (idx_gt hp))
  have g : (1028812880431:ℝ)*lg v.1 < 5693000 * (idx v).totient := by
    have z := out31 hp exc ne o hl
    push_cast at z
    exact z
  have u := frame31.outside_size v r
  change (idx v).totient*frame31.outside r v ≤ r+25*2^24+(1+25*2)*(idx v).totient at u
  have t : (((idx v).totient:ℝ)*frame31.outside r v) ≤
      (r:ℝ)+25*2^24+(1+25*2)*(idx v).totient := by exact_mod_cast u
  have hi : (r:ℝ) ≤ 1028812880431 := by exact_mod_cast high
  have h := mul_le_mul_of_nonneg_right t (lg_pos v.1)
  have c := mul_le_mul_of_nonneg_right logp (Nat.cast_nonneg (idx v).totient : (0:ℝ) ≤ _)
  have b := mul_le_mul_of_nonneg_right hi (lg_pos v.1)
  rw [lg_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (idx v).totient by exact_mod_cast nd)
  linarith only [g,h,c,b,Nat.cast_nonneg (α:=ℝ) (idx v).totient]

theorem upper_prime31 (hp : Nat.Prime p) (le : p ≤ 2^25)
    (o : 3953437 ≤ p) (high : r ≤ 1028812880431) :
    lg (p^up r p.totient) ≤ 5702939 := by
  have h := later31 o hp
  have logp := (lg_le le).trans (lg_bin _).le
  norm_num at logp
  have u : (p.totient:ℝ)*up r p.totient ≤ (r:ℝ)+p.totient := by exact_mod_cast ceiling_size r p.totient
  have hi : (r:ℝ) ≤ 1028812880431 := by exact_mod_cast high
  have t := mul_le_mul_of_nonneg_right u (lg_pos p)
  have c := mul_le_mul_of_nonneg_right logp (Nat.cast_nonneg p.totient : (0:ℝ) ≤ _)
  have b := mul_le_mul_of_nonneg_right hi (lg_pos p)
  rw [lg_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < p.totient by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  linarith only [h,t,c,b]

end
end Shortest.Frequency
