import Symmetry.Parity
import Symmetry.Dyadic

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A simultaneous lift on integer polynomials. Parity is imposed on
all coefficients, including the zero tail of the block. -/

open Obstruction (red)
variable {n Z k a s : ℕ}

theorem bit_coprime (h : Z%29 = 1) : IsCoprime (red 2 (delta Z ^ k)) (red 2 phi) := by
  obtain ⟨B,e⟩ := block_center 1 29
  obtain ⟨U,d⟩ := delta_mod h
  have t : C 29 = B * delta Z + (1 - B * delta 1 * U) * phi := by
    have hh : C 29 - phi = delta 1 * B := by simpa [phi] using e
    rw [sub_eq_iff_eq_add.mp hh,sub_eq_iff_eq_add.mp d,← phi_mul]
    ring
  rw [map_pow]
  apply IsCoprime.pow_left
  refine ⟨red 2 B,red 2 (1 - B * delta 1 * U),?_⟩
  rw [← map_mul,← map_mul,← map_add,← t,bit29]

theorem bit_correct {V : ℤ[X]} (h : red 2 (delta Z ^ k * phi) ∣ red 2 (block 1 n - V)) :
    ∃ B : ℤ[X], C 2 ∣ block 1 n - V - delta Z ^ k * phi * B := by
  obtain ⟨T,eq⟩ := h
  obtain ⟨R,r⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod 2))
    (ZMod.ringHom_surjective _) T
  refine ⟨R,?_⟩
  change red 2 R = T at r
  apply (Obstruction.reduce_zero 2 _).mp
  rw [map_sub,map_mul,r,eq,sub_self]

structure Matched (n s k Z : ℕ) (H : ℤ[X]) : Prop where
  ideal : delta Z ^ k ∣ H
  cycle : delta 29 ∣ H - C ((29:ℤ)^s)*profile
  odd : C 2 ∣ block 1 n - H

theorem cycle_factor (p : 0 < k) : delta 29 ∣ delta Z ^ k * phi := by
  rw [← phi_mul,mul_comm (delta Z ^ k)]
  exact mul_dvd_mul dvd_rfl (dvd_trans (delta_one Z) (dvd_pow_self _ p.ne'))

theorem odd_lift (z : Z%29 = 1) (k0 : k = 28*s+4) (rem : n%29 = 18)
    (div : Z*2^a ∣ n) (wide : k < 2^a) :
    ∃ H, Matched n s k Z H := by
  obtain ⟨V,v,hv⟩ := lift_step s z
  rw [← k0] at v
  have d : red 2 (delta Z ^ k * phi) ∣ red 2 (block 1 n - V) := by
    rw [map_mul]
    refine (bit_coprime z).mul_dvd ?_ (block_parity rem hv)
    rw [map_sub]
    exact dvd_sub (dyadic_order div wide) (bit_map v)
  obtain ⟨B,h⟩ := bit_correct d
  refine ⟨V+delta Z ^ k * phi * B,dvd_add v
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),?_,?_⟩
  · rw [add_sub_right_comm]
    exact dvd_add hv (dvd_mul_of_dvd_left (cycle_factor (by omega)) _)
  · rwa [← sub_sub]

end

end Symmetry
