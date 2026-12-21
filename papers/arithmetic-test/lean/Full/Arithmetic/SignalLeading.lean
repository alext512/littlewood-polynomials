import Arithmetic.Resolution

/-! Equations (19) and (20) for every conjugate at an entry strictly
above its padding. The hypotheses here are supplied by eighteen. -/
namespace Arithmetic.Harmonic.Resolution
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D n : ℕ} {u B : ℕ → ℝ} {g : ℕ → ℤ} {p : ℕ → ℕ}
variable (R : Resolution D n u B g p)

def leading (t : Root D) := beta (padded (levels R.G p) R.correction) t

theorem leading_eq {t : Root D} (ht : p t.1 < levels R.G p t.1) :
    beta (combine R.correction R.baseline) t = R.leading t :=
  same_beta _ _ ht

theorem recurrent_difference :
    Recurs n ((layers D p).map toC) ((fun i => (u i:ℂ)) - intSeq R.G) := by
  have he : Recurs n ((layers D p).map toC) (values R.baseline) :=
    fun i _ => congrFun (generated R.baseline).kills i
  apply he.congr
  intro i hi
  rw [Pi.sub_apply,← R.signal_grid i hi,values,values,combined_values,R.expansion.start]
  rw [add_sub_cancel_left]

theorem nineteen {t : Root D} (ht : p t.1 < levels R.G p t.1) {X : ℕ}
    (hx : 8 * D^4 ≤ X) (hn : X ≤ n) (hp : 0 < X) {E : ℝ} (he : ∀ i < n, |u i| ≤ E) :
    ‖R.leading t‖ ≤ (6 * (max 1 (levels R.G p t.1-1):ℕ) / (X:ℝ))^(levels R.G p t.1-1) * E := by
  apply (R.expansion.with_padding p).nineteen R.padded_limits ht hx hn hp R.recurrent_difference
  intro i hi
  simpa only [Complex.norm_real,Real.norm_eq_abs] using he i hi

theorem twenty {t : Root D} (ht : p t.1 < levels R.G p t.1) :
    let a := levels R.G p
    let z := rate t
    let y := drive (deleted D t.1 a z) (intSeq R.G) 0
    R.leading t ∈ IntermediateField.adjoin ℚ {z} ∧
      y ≠ 0 ∧ IsIntegral ℤ y ∧
      y = z^(a t.1-1) * R.leading t * eval z (derivative (cyclotomic t.1 ℂ)) ^ a t.1 *
        ∏ e ∈ (Icc 1 D).erase t.1.val, eval z (cyclotomic e ℂ) ^ a e := by
  have he := R.expansion.with_padding p
  have hf := (Nat.zero_le _).trans_lt ht
  exact ⟨he.beta_field R.padded_limits.le t,detected R.padded_limits t.1.property ht
    (primitive t),algebraic_integer t.1.property (primitive t) hf _,he.twenty hf⟩

end
end Arithmetic.Harmonic.Resolution
