import Arithmetic.SignalPrice

/-! Recover the factor one half in (22) from the sharp price. -/
namespace Arithmetic.Grid
open Finset Filter
noncomputable section

variable {m n k D d : ℕ} {a : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}
variable {p f : ℕ → ℕ}

theorem absorb_error (hm : Regular m) (hd : d ∈ band m) {r : ℕ}
    (hr : 0 < r) (hr' : r ≤ Arithmetic.depth m) :
    Real.log r.factorial + (r:ℝ)*(4 + Real.log d) + 75*Real.log (scale m) ≤
      (r:ℝ) * (width m/2) := by
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : Real.log (scale m) ≤ Real.log m :=
    Real.log_le_log (by linarith [hm.scale_large]) (scale_le m)
  have he : Real.log d + Real.log r + 4 ≤ 84 * Real.log m := by
    linarith [hm.log_one,band_log hd,band_log (show r ∈ band m from mem_Icc.mpr ⟨hr,hr'⟩)]
  have hw : 159 * Real.log m ≤ width m/2 := by linarith [hm.small,hm.log_one]
  linarith only [factorial_log (le_refl r),hs,mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg (α := ℝ) r),mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (α := ℝ) r),mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg m)]

theorem twenty_two (hm : Regular m) (hD : D ≤ Arithmetic.depth m) (ha : Allowed m a)
    (hi : Inequality m D a p f) (hd : d ∈ Icc 1 D) (hu : p d < f d) (hf : f d ≤ D) :
    width m / 2 * heft f d ≤ row (Icc 1 D) d f := by
  have hr : 0 < f d := (Nat.zero_le _).trans_lt hu
  have hd' : d ∈ band m := mem_Icc.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2.trans hD⟩
  have he := absorb_error hm hd' hr (hf.trans hD)
  have hh : width m * (f d:ℝ) ≤ (((f d-1:ℕ):ℝ) + (a+eps m)/2) * scale m := by
    have hh := mul_le_mul_of_nonneg_left (width_le_scale hm.ge)
      (Nat.cast_nonneg (α := ℝ) (f d-1))
    have ht := mul_le_mul_of_nonneg_right ha.1
      (scale_pos (show 0 < m by have := hm.ge; omega)).le
    rw [Nat.cast_sub hr,Nat.cast_one] at hh ⊢
    unfold width at *
    linarith
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
  rw [heft,← mul_assoc,← le_div_iff₀ hφ]
  linarith [hi d hd hu]

end
end Arithmetic.Grid
