import Arithmetic.Signal

/-! A simultaneous choice of the extension in (18), its unpadded
coefficient polynomials and the comparison with the original signal. -/
namespace Arithmetic.Harmonic
open Finset Filter Polynomial
open scoped Classical
noncomputable section

structure Resolution (D n : ℕ) (u B : ℕ → ℝ) (g : ℕ → ℤ) (p : ℕ → ℕ) where
  recurrence : ℤ[X]
  tiny : Tiny (layers D p) recurrence D
  coefficients : ∀ i, |recurrence.coeff i| ≤ 1
  G : ℕ → ℤ
  Z : ℤ → ℤ
  agrees : ∀ i < n, G i = g i
  shifts : ∀ b ≤ D+1, Symmetry.act (expand ℤ b recurrence) G = 0
  correction : Coeffs D (multiplicities G)
  baseline : Coeffs D p
  expansion : Expanded (intSeq G) correction
  limits : Chain D (fun _ => 0) (multiplicities G) G
  padded_limits : Chain D p (levels G p) G
  integer : ∀ i : ℤ, (Z i:ℂ) = continuation correction i
  baseline_grid : ∀ i < n, values baseline i = (B i:ℂ)
  signal_grid : ∀ i < n, values (combine correction baseline) i = (u i:ℂ)

variable {D n m k : ℕ} {u B : ℕ → ℝ} {a : ℝ} {g : ℕ → ℤ} {p : ℕ → ℕ}

theorem resolve (hm : Deep m) (hm' : 32768 ≤ m) (h : Grid.Signal m n k a u B g) :
    Nonempty (Resolution (Grid.ceiling m) n u B g (basePad m k a)) := by
  obtain ⟨A,G,hA,hcoef,hG,hg,hb⟩ := h.extend hm hm'
  have hl := hA.limited hg hb
  obtain ⟨c,hc,_⟩ := expanded_exact hl
  obtain ⟨Z,_,hZ⟩ := hc.integral hA.cst hg
  have hB : Recurs n ((layers (Grid.ceiling m) (basePad m k a)).map toC)
      (fun i => (B i:ℂ)) := by
    rw [h.layers hm hm',← rC_toReal]
    exact (Grid.recurs_map rC).mpr ((Grid.base_span_iff (h.list hm.room) _).mp h.span)
  obtain ⟨d,hd⟩ := finite_decompose hB
  refine ⟨⟨A,by rw [h.layers hm hm']; exact hA,hcoef,G,Z,hG,hb,c,d,hc,
    hl.chain (fun _ _ => Nat.zero_le _),levels_chain hl (fun i _ => h.allowance hm hm' i),
    hZ,hd,?_⟩⟩
  intro i hi
  rw [values,combined_values,hc.start]
  change (G i:ℂ) + values d i = _
  rw [hd i hi,hG i hi,h.off i hi]
  push_cast
  ring

theorem eighteen :
    ∀ᶠ m : ℕ in atTop, ∀ n k a u B g, Grid.Signal m n k a u B g →
      Nonempty (Resolution ⌈scale m^14⌉₊ n u B g (basePad m k a)) := by
  filter_upwards [deep_eventually,eventually_ge_atTop 32768] with m hm hm'
  exact fun _ _ _ _ _ _ h => resolve hm hm' h

namespace Resolution

variable (R : Resolution D n u B g p)

theorem identity (x : ℤ) :
    (R.Z x:ℂ) = ∑ t : Root D, rate t ^ x * eval (x:ℂ) (component R.correction t) :=
  R.integer x

theorem initial (i : ℕ) (hi : i < n) : R.Z i = g i := by
  have he : (R.Z i:ℂ) = (R.G i:ℂ) :=
    (R.integer i).trans (R.expansion.start i)
  exact (Int.cast_injective he).trans (R.agrees _ hi)

theorem equal_degrees (t : Root D) :
    (multiplicities R.G t.1 = 0 → component R.correction t = 0) ∧
      (0 < multiplicities R.G t.1 →
        (component R.correction t).degree = ↑(multiplicities R.G t.1-1)) :=
  ⟨empty_component _ _,R.expansion.active R.limits⟩

theorem baseline_shift (b : ℕ) (x : ℤ) :
    twoSided ((expand ℤ b R.recurrence).map toC) (continuation R.baseline) x = 0 :=
  (generated R.baseline).transport
    (drive_kill (Polynomial.map_dvd toC (R.tiny.stretches b)) (generated R.baseline).kills) x

theorem correction_shift (b : ℕ) (hb : b ≤ D+1) (x : ℤ) :
    twoSided ((expand ℤ b R.recurrence).map toC) (continuation R.correction) x = 0 :=
  R.expansion.transport ((minimal_dvd _ _).mp (minimal_int R.G _ (R.shifts b hb))) x

theorem signal_shift (b : ℕ) (hb : b ≤ D+1) (x : ℤ) :
    twoSided ((expand ℤ b R.recurrence).map toC)
      (continuation (combine R.correction R.baseline)) x = 0 := by
  have h := R.correction_shift b hb x
  have h' := R.baseline_shift b x
  simp only [twoSided,combined_values,mul_add,sum_add_distrib] at *
  rw [h,h',add_zero]

end Resolution

end
end Arithmetic.Harmonic
