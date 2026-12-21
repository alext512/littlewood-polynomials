import Sw.DeltaTranslate
import Sw.FlipOrder

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem paper_33_62 (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (l : A.natDegree ≤ n) (low : ∀ i < b, value A i z = 0) (σ : ℤ) :
    value (C σ * reflect n A) b z =
      σ*(-1:ℂ)^b*z^n*conj (value A b z) := by
  have g : ∀ i < b, value A i (conj z) = 0 := by
    intro i hi
    rw [val_conj,low i hi,map_zero]
  have x : (reflect n A).natDegree < n+1 := Nat.lt_succ.mpr (mirror_len l)
  rw [val_scale,←val_conj,←translated (Nat.lt_succ.mpr l) (-(n:ℂ)) g,
    sum_form x,←sum_range_reflect,mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hi',
    round_trip prim pd hi',Nat.cast_sub hi']
  rw [show (n:ℂ)-i = -1*((i:ℂ) + -(n:ℂ)) by ring,mul_pow]
  ring

theorem flip_at (pd : 0 < d) (prim : IsPrimitiveRoot z d)
    (l : A.natDegree < n) (h : phi d^b ∣ A) (r : ℕ) :
    value (flipAt (n-1) r A) b z =
      (-1:ℂ)^r*(-1:ℂ)^b*z^(n-1)*conj (value A b z) := by
  obtain ⟨G,eq⟩ := h
  have low : ∀ i < b, value A i z = 0 := by
    rw [eq]
    exact (val_power ((point pd prim).mp (dvd_refl _)) b G).1
  rw [flipAt,paper_33_62 pd prim (Nat.le_sub_one_of_lt l) low]
  push_cast
  rfl

end Adjustments

end
end Shortest.Frequency
