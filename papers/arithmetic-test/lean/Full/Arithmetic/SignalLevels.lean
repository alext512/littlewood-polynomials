import Arithmetic.SignalAbsorb
import Arithmetic.Rigidity
import Arithmetic.SmallCost

/-! Quantitative estimates (23) and (24) for the actual multiplicities
of the expansion in (18), including padded entries. -/
namespace Arithmetic.Grid
open Finset Filter Polynomial
noncomputable section

variable {m n k d : ℕ} {a : ℝ} {u B : ℕ → ℝ} {g : ℕ → ℤ}
variable {f : ℕ → ℕ}

theorem constrain (hm : Deep m) (hm' : 32768 ≤ m) (h : Signal m n k a u B g)
    (R : Harmonic.Resolution (ceiling m) n u B g (basePad m k a)) :
    Constraints m k a (Harmonic.levels R.G (basePad m k a)) := by
  have hl := R.tiny.limited (by simpa only [expand_one] using R.shifts 1 (by omega)) R.shifts
  have hD := ceiling_depth hm'
  have hl' : Limited (minimal (intSeq R.G)) (Arithmetic.depth m) :=
    ⟨hl.ne,hl.degree.trans hD,fun z hz => (Icc_subset_Icc le_rfl hD) (hl.torsion z hz)⟩
  have C := Harmonic.levels_chain hl' (p := basePad m k a) (fun d _ => hm.pad_size h.bound _ d)
  have hc := h.row hm.toSpace.toRegular
  refine ⟨hm,h.positive,h.bound,h.level,C.ge,C.le,
    C.two_factorials (u := fun i => (u i:ℂ)) hm h.grid ?_ ?_⟩
  · simp only [basePad,layers_base hm.room h.bound h.level hm.five]
    exact hc.recur.complex (base_monic hm.room h.bound h.level) R.agrees
  · intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hc.small hm i hi

theorem twenty_three (hc : Constraints m k a f) (hd : d ∈ band m) (hne : d ≠ 1) :
    width m * heft f d ≤ 960*k*Real.log (scale m) := by
  have he := log_scale_bound (m := m) (by have := hc.deep.room.1; omega)
  by_cases hp : IsPrimePow d
  · have hh : Real.log d.minFac ≤ 80*Real.log (scale m) := by
      linarith [log_minFac_le hp.pos,band_log hd]
    linarith [hc.pp hd hp,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) k)]
  · have hs : 0 ≤ Real.log (scale m) := by linarith [hc.deep.log_one]
    rw [heft,hc.no_mixed hd hne hp,Nat.cast_zero,zero_mul,mul_zero]
    positivity

theorem twenty_four (hc : Constraints m k a f) {p i : ℕ}
    (hd : p^i ∈ band m) (hp : Nat.Prime p) (hi : 0 < i) :
    width m * heft f (p^i) ≤ 12*k*Real.log p := by
  have he := hc.pp hd (show IsPrimePow (p^i) from ⟨p,i,hp.prime,hi,rfl⟩)
  rwa [hp.pow_minFac hi.ne'] at he

end
end Arithmetic.Grid
