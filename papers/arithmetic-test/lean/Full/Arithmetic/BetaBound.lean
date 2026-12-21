import Arithmetic.PaddedExpansion

/-! The exact bound (19). At positive height use the stride ⌊X/(2h)⌋.
At height zero no difference is necessary. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D n b : ℕ} {f p : ℕ → ℕ} {g : ℕ → ℤ} {c : Coeffs D f}
variable {u : ℕ → ℂ} {E : ℝ} {t : Root D}

theorem Expanded.stride (hc : Expanded (intSeq g) c) (h : Chain D p f g)
    (ht : p t.1 < f t.1) (hb : D^4 + (f t.1-1)*b < n)
    (hr : Recurs n ((layers D p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ E) :
    (b:ℝ)^(f t.1-1) * ‖beta c t‖ ≤ 2^(f t.1-1) * E := by
  have he := h.diff_bound t.1.property ht (primitive t) hb hr hs
  rw [hc.top ((Nat.zero_le _).trans_lt ht),norm_mul,norm_mul,norm_pow,
    primitive_norm (mem_Icc.mp t.1.property).1 (primitive t),one_pow,one_mul,
    ← mul_assoc,mul_comm _ (‖eval _ _‖)] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr (side_ne t.1.property (primitive t) h.le))

theorem stride_fit {X j : ℕ} (hj : j ≤ D) (hx : 8 * D^4 ≤ X) (hn : X ≤ n) :
    D^4 + j * (X / (2*j)) < n ∧ X ≤ 3 * max 1 j * (X / (2*j)) ∨ j = 0 := by
  by_cases h : j = 0
  · exact .inr h
  left
  have hj' : j ≤ D^4 := hj.trans (Nat.le_self_pow (by decide) _)
  have he := Nat.mul_div_le X (2*j)
  have hu := Nat.lt_div_mul_add (a := X) (by omega : 0 < 2*j)
  rw [Nat.mul_comm (X / (2*j)),Nat.mul_assoc] at hu
  rw [Nat.mul_assoc] at he
  rw [max_eq_right (by omega : 1 ≤ j),Nat.mul_assoc]
  constructor <;> omega

theorem Expanded.nineteen (hc : Expanded (intSeq g) c) (h : Chain D p f g)
    (ht : p t.1 < f t.1) {X : ℕ} (hx : 8 * D^4 ≤ X) (hn : X ≤ n) (hp : 0 < X)
    (hr : Recurs n ((layers D p).map toC) (u-intSeq g))
    (hs : ∀ i < n, ‖u i‖ ≤ E) :
    ‖beta c t‖ ≤ (6 * (max 1 (f t.1-1):ℕ) / (X:ℝ))^(f t.1-1) * E := by
  let j := f t.1.val-1
  let b := X / (2*j)
  have hj : j ≤ D := (Nat.sub_le _ _).trans (h.le _ t.1.property)
  rcases stride_fit hj hx hn with ⟨hb,he⟩|he
  · have hb' : (0:ℝ) < b := by
      have hb0 : b ≠ 0 := by
        intro h0
        change X ≤ 3 * max 1 j * b at he
        rw [h0,mul_zero] at he
        omega
      exact_mod_cast Nat.pos_of_ne_zero hb0
    have hX : (0:ℝ) < X := by positivity
    have hh : (2:ℝ)/b ≤ 6 * (max 1 j:ℕ) / (X:ℝ) := by
      rw [div_le_div_iff₀ hb' hX]
      have h' : (X:ℝ) ≤ 3 * (max 1 j:ℕ) * (b:ℝ) := by exact_mod_cast he
      linarith
    have hE := (norm_nonneg _).trans (hs _ (hp.trans_le hn))
    refine le_trans (b := ((2:ℝ)/b)^j * E) ?_
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) hE)
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hc.stride h ht hb hr hs
  · have hb : D^4+j*0 < n := by omega
    have hh := hc.stride h ht hb hr hs
    dsimp [j] at he
    simpa only [he,pow_zero,one_mul] using hh

end
end Arithmetic.Harmonic
