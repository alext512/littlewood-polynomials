import Symmetry.Ramification

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The mod-two image of a long enough dyadic repetition is
divisible by every required power of the stride difference. -/

open Obstruction (red)
variable {n Z k a : ℕ}

theorem bit_map {x y : ℤ[X]} (d : x ∣ y) : red 2 x ∣ red 2 y := by
  obtain ⟨z,rfl⟩ := d
  rw [map_mul]
  exact dvd_mul_right _ _

theorem bit_delta (Z : ℕ) : red 2 (delta Z) = X^Z - 1 := by
  rw [delta,map_sub,map_one,map_pow]
  exact congrArg (fun x : (ZMod 2)[X] => x^Z - 1) (Polynomial.map_X (Int.castRingHom (ZMod 2)))

theorem bit_nonzero : red 2 (delta 1) ≠ 0 := by
  rw [bit_delta]
  exact (show (X^1-1 : (ZMod 2)[X]).Monic by
    simpa using monic_X_pow_sub_C (1:ZMod 2) (by decide : (1:ℕ) ≠ 0)).ne_zero

theorem bit_power (Z a : ℕ) :
    red 2 (delta Z) ^ (2^a) = red 2 (delta (Z*2^a)) := by
  rw [bit_delta,bit_delta,sub_pow_char_pow (p := 2),one_pow,pow_mul]

theorem dyadic_order (d : Z * 2^a ∣ n) (wide : k < 2^a) :
    red 2 (delta Z ^ k) ∣ red 2 (block 1 n) := by
  apply (mul_dvd_mul_iff_right bit_nonzero).mp
  rw [← map_mul (red 2) (block 1 n),show block 1 n * delta 1 = delta n by
    simpa using (block_difference 1 n).symm]
  refine dvd_trans (mul_dvd_mul (dvd_refl _) (bit_map (delta_one Z))) ?_
  rw [map_pow,← pow_succ]
  refine dvd_trans (pow_dvd_pow _ wide) ?_
  rw [bit_power]
  exact bit_map (delta_dvd d)

end

end Symmetry
