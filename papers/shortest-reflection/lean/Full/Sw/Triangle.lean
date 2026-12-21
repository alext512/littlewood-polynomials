import Sw.Dot

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Smooth

def tri : ℕ → ℤ
  | 0 => 0
  | m+1 => tri m + (m+1:ℕ)
def vol : ℕ → ℤ
  | 0 => 0
  | m+1 => vol m + tri (m+1)

theorem tri_pos (m : ℕ) : 0 ≤ tri m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [tri]; exact add_nonneg ih (Int.natCast_nonneg _)

theorem vol_pos (m : ℕ) : 0 ≤ vol m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => rw [vol]; exact add_nonneg ih (tri_pos _)

theorem volume (m : ℕ) : 2*tri m = (m:ℤ)*(m+1) ∧
    3*vol m = (m+2:ℤ)*tri m := by
  induction m with
  | zero => simp [tri,vol]
  | succ m ih =>
    rw [vol,tri,Nat.cast_succ]
    constructor <;> nlinarith [ih.1, ih.2]

def row (d : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => 1 + X^d*row d m
def stairs (d : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => stairs d m + row d (m+1)
def pack (d : ℕ) : ℕ → ℤ[X]
  | 0 => 0
  | m+1 => pack d m + stairs d (m+1)

theorem stairs_step (d m : ℕ) :
    stairs d (m+1) = C ((m:ℤ)+1) + X^d * stairs d m := by
  induction m with
  | zero => simp [stairs,row]
  | succ m ih =>
    conv => lhs; rw [stairs,ih,row]
    simp only [Nat.cast_succ, stairs,map_add,map_one]
    ring

theorem pack_step (d m : ℕ) :
    pack d (m+1) = C (tri (m+1)) + X^d*pack d m := by
  induction m with
  | zero => simp [pack,stairs,row,tri]
  | succ m ih =>
    conv => lhs; rw [pack,ih,stairs_step]
    simp only [pack,tri,Nat.cast_succ,map_add]
    ring

theorem square_sum (F : ℤ[X]) (d m : ℕ) :
    2*dot F (stairs d m*F) =
      (m:ℤ)*dot F F + dot (row d m*F) (row d m*F) := by
  induction m with
  | zero => simp [stairs,row]
  | succ m ih =>
    rw [stairs,add_mul,map_add,row,add_mul,one_mul,mul_assoc,
        map_add,add_square,shift,Nat.cast_succ]
    linarith

theorem incremental (F : ℤ[X]) (d m : ℕ) :
    dot F (pack d m*F) ≤ dot F (pack d (m+1)*F) := by
  rw [pack,add_mul,map_add]
  have z := square_sum F d (m+1)
  have w := mul_nonneg (Int.natCast_nonneg (m+1)) (pos F)
  linarith [pos (row d (m+1)*F)]

theorem contraction (F : ℤ[X]) (d m : ℕ) :
    dot (pack d m*F) (pack d m*F) ≤ 2*vol m*dot F (pack d m*F) := by
  induction m with
  | zero => simp [pack,vol]
  | succ m ih =>
    have v := le_trans ih (mul_le_mul_of_nonneg_left (incremental F d m)
      (mul_nonneg (by decide : (0:ℤ) ≤ 2) (vol_pos m)))
    rw [pack_step,add_mul,mul_assoc (X^d),map_add,scale] at v
    rw [vol,pack_step,add_mul,mul_assoc (X^d),weighted,shift,map_add,scale]
    linarith [mul_nonneg (sq_nonneg (tri (m+1))) (pos F)]

end Smooth

end
end Shortest.Frequency
