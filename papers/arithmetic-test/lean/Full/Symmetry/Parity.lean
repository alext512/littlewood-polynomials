import Symmetry.CyclicLift
import Mathlib.RingTheory.Coprime.Lemmas

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The two mod-two factors are coprime. The size of the dyadic
part covers the polynomial factor, and n modulo 29 covers the cycle. -/

open Obstruction (red)
variable {n Z k a : ℕ}

theorem bit29 : red 2 (C 29) = 1 := by
  change (C (29:ℤ)).map (Int.castRingHom (ZMod 2)) = 1
  rw [map_C,show Int.castRingHom (ZMod 2) 29 = 1 by decide, C_1]

theorem bit_sign {z : ℤ} (e : z = 1 ∨ z = -1) : red 2 (C z) = 1 := by
  rcases e with rfl|rfl
  · simp
  · change (C (-1:ℤ)).map (Int.castRingHom (ZMod 2)) = 1
    rw [map_C,show Int.castRingHom (ZMod 2) (-1) = 1 by decide,C_1]

theorem profile_bit : red 2 profile = red 2 (block 1 18) := by
  rw [profile,Obstruction.polynomial,block,map_sum,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul,bit_sign,Nat.mul_one,one_mul]
  simp only [pattern,if_pos (mem_range.mp hi)]
  split <;> simp

theorem block_one (n : ℕ) : block 1 n * delta 1 = delta n := by
  simpa only [Nat.mul_one] using (block_difference 1 n).symm

theorem block_cycle (h : n%29 = 18) : phi ∣ block 1 n - block 1 18 := by
  apply (mul_dvd_mul_iff_right (delta_ne (by decide : 0 < 1))).mp
  rw [phi_mul,sub_mul,block_one,block_one]
  have sub : 29 ∣ n-18 := Nat.dvd_of_mod_eq_zero (by omega)
  have f : delta n - delta 18 = delta (n-18) * X^18 := by
    rw [delta,delta,delta,sub_mul,one_mul,← pow_add,Nat.sub_add_cancel (by omega : 18 ≤ n)]
    ring
  rw [f]
  exact dvd_mul_of_dvd_left (delta_dvd sub) _

theorem block_parity {V : ℤ[X]} {s : ℕ} (h : n%29 = 18)
    (v : delta 29 ∣ V - C ((29:ℤ)^s)*profile) :
    red 2 phi ∣ red 2 (block 1 n - V) := by
  have d : phi ∣ V - C ((29:ℤ)^s)*profile := dvd_trans
    (by rw [← phi_mul]; exact dvd_mul_right _ _) v
  have m := _root_.map_dvd (red 2) d
  rw [map_sub,map_mul,map_pow,map_pow,bit29,one_pow,one_mul,profile_bit] at m
  have c := _root_.map_dvd (red 2) (block_cycle h)
  rw [map_sub] at c ⊢
  simpa using dvd_sub c m

end

end Symmetry
