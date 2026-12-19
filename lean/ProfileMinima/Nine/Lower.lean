import Nine.Gain
import Nine.Arithmetic

namespace Nine
open Finset

/-! Cost bounds for deviations before any restriction to the table. -/

variable {g : ℕ} {r : Remainder} {v : Vec}

theorem first_mono (g : ℕ) (r : Remainder) {a b : ℤ} (le : a ≤ b) :
    firstValue g r a ≤ firstValue g r b := by
  have := mul_le_mul_of_nonneg_left le (power_pos g).le
  unfold firstValue
  omega

theorem mass_mono (g : ℕ) (r : Remainder) {a b : ℤ} (le : a ≤ b) :
    massValue g r a ≤ massValue g r b := by
  have := mul_le_mul_of_nonneg_left le (power_pos g).le
  unfold massValue
  omega

theorem slot_value (g : ℕ) (r : Remainder) (v : Vec) (i : Fin 9) :
    build g r v i = scale g r * band r i + power g * v i := by
  simp [build,scale,mul_add,mul_assoc]

theorem first_lower (g : ℕ) (r : Remainder) (v : Vec) :
    firstValue g r (corr r v) ≤ first (build g r v) := by
  let ok (t : ℤ) := scale g r * height r + power g * t ≤ peak (build g r v)
  have both {a b : ℤ} (u : ok a) (w : ok b) : ok (max a b) := by
    rw [max_def]
    split <;> assumption
  have pos (i : Fin 9) (e : band r i = height r) : ok (v i) := by
    have d := (le_abs_self _).trans (le_peak (build g r v) i)
    rwa [slot_value,e] at d
  have neg (i : Fin 9) (e : band r i = -height r) : ok (-v i) := by
    have d := (neg_le_abs _).trans (le_peak (build g r v) i)
    rw [slot_value,e,mul_neg,neg_add,neg_neg] at d
    unfold ok
    rwa [mul_neg]
  suffices ok (corr r v) by
    unfold ok at this
    unfold first firstValue
    omega
  unfold corr
  split
  · rename_i e
    exact both (both (both (pos 1 (by simp [band,height,e])) (pos 4 (by simp [band,height,e])))
      (pos 7 (by simp [band,height,e])))
      (both (both (neg 8 (by simp [band,height,e])) (neg 5 (by simp [band,height,e])))
        (neg 2 (by simp [band,height,e])))
  · rename_i e
    exact both (both (neg 0 (by simp [band,height,e])) (neg 3 (by simp [band,height,e])))
      (neg 6 (by simp [band,height,e]))

theorem central_build (g : ℕ) (e : oddRow r) (v : Vec) :
    central (build g r v) = power g * central v := by
  simp [central,slot_value,band,e,abs_mul,abs_of_pos (power_pos g),mul_add]

theorem mass_lower (g : ℕ) (e : oddRow r) (h : Flat v) :
    massValue g r (central v) ≤ mass (build g r v) := by
  have a := right_lower (build g r v)
  have b := left_lower (build g r v)
  have t := scale_pos g r
  simp [build_proj g r h,target,shape,e,abs_of_pos (by omega : 0 < 3*scale g r)] at a b
  rw [massValue,mass_parts,central_build g e]
  omega

end Nine
