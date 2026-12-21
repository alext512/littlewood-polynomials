import Sw.Tint

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays

variable {d m p i j b t a k n r : ℕ} {F G : ℤ[X]} {y : Word}

theorem Wraps.slot_at (h : Wraps d y) (i : ℕ) (F : ℤ[X]) :
    slot d i (tint y F) = y i * slot d i F := by
  induction F using Polynomial.induction_on' with
  | add G H a b => rw [map_add,map_add,map_add,a,b,mul_add]
  | monomial j c =>
    rw [tint_one,read_one,read_one]
    split
    next he => rw [←he,h.modulo]
    next => rw [mul_zero]

theorem layer_slot_base (h : i < d) : slot d i (layer d 1) = 1 := by
  have eq : layer d 1 = poly d (fun _ => 1) := by simp [layer,poly,Obstruction.polynomial]
  rw [eq,direct_slot _ h]

theorem layer_at (F : ℤ[X]) (h : i < d) :
    slot d i (layer d 1 * F) = F.eval 1 := by
  have l : X-1 ∣ F-C (F.eval 1) := by
    simpa using (dvd_iff_isRoot.mpr (show IsRoot (F-C (F.eval 1)) 1 from by simp [IsRoot]))
  have q := mul_dvd_mul_left (layer d 1) l
  rw [mul_comm _ (X-1),layer_line,mul_sub,mul_comm _ (C (F.eval 1))] at q
  have g := (cycle_iff (Nat.zero_lt_of_lt h)).mp q i h
  rwa [map_sub,scalar_slot,layer_slot_base h,mul_one,sub_eq_zero] at g

theorem Wraps.read (h : Wraps d y) (hd : 0 < d) (F : ℤ[X]) :
    X^d-1 ∣ tint y (layer d 1 * F) - C (F.eval 1) * poly d y := by
  rw [cycle_iff hd]
  intro i hi
  rw [map_sub,h.slot_at,scalar_slot,direct_slot y hi,layer_at F hi,mul_comm,sub_self]

end
end Shortest.Frequency
