import Sw.Core

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {p j k n u i b a r : ℕ}

theorem endpoint (bp : 2 ≤ b) (pb : b ≤ p) (hp : Nat.Prime p)
    (ij : i ≤ j) (l : b^a ≤ 2^r)
    (z : k*r < u*(b^i*(b-1))*a) :
    (k:ℝ)*lg p < u*(p^(j+1)).totient := by
  have g : (k:ℝ)*r < u*((b:ℝ)^i*(b-1))*a := by
    have e : ((b-1:ℕ):ℝ) = b-1 := by rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    rw [← e]
    exact_mod_cast z
  have first : (k:ℝ)*lg b < u*((b:ℝ)^i*(b-1)) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg a)
    have m := mul_le_mul_of_nonneg_left (log_num l) (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    linarith
  have weight := log_ratio bp pb
  have h : (b:ℝ)^i ≤ (p:ℝ)^j := by
    exact_mod_cast (Nat.pow_le_pow_left pb i).trans (Nat.pow_le_pow_right hp.pos ij)
  have sw : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have sb : (1:ℝ) < b := by exact_mod_cast bp
  have t := mul_lt_mul_of_pos_right first (sub_pos.mpr sw)
  have q := mul_le_mul_of_nonneg_right h
    (show (0:ℝ) ≤ u*((b:ℝ)-1)*(p-1) by
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith))
  rw [Nat.totient_prime_pow hp (Nat.succ_pos j),Nat.succ_sub_one,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_sub hp.pos,Nat.cast_one]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr sb.le)
  linarith [mul_le_mul_of_nonneg_left weight (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem prev_gap {lo hi : ℕ} (check : ∀ i : Fin (hi-lo-1), ¬Nat.Prime (lo+1+i.val))
    (l : lo < p) (hp : Nat.Prime p) : hi ≤ p := by
  by_contra! h
  have b := check ⟨p-(lo+1),by omega⟩
  rw [show lo+1+(⟨p-(lo+1),by omega⟩:Fin (hi-lo-1)).val=p by
    exact Nat.add_sub_of_le l] at b
  exact b hp

def cut31 : ℕ → ℕ
  | 0 => 3953353
  | 1 => 1367
  | 2 => 107
  | 3 => 29
  | 4 => 13
  | 5 => 7
  | 6 | 7 => 5
  | 8 | 9 | 10 => 3
  | _ => 1

def cut3 : ℕ → ℕ
  | 0 => 42409
  | 1 => 139
  | 2 => 23
  | 3 => 7
  | 4 => 5
  | 5 | 6 => 3
  | _ => 1

end
end Shortest.Frequency
