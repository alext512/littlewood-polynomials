import Arithmetic.LargeProduct
import Arithmetic.RealCutoff

/-! The real endpoint used for (43). A zero sentinel gives the empty
range its correct limiting value even when x = 0. -/
namespace Arithmetic
open Filter
open scoped Topology Classical
noncomputable section

def primeRange (m k : ℕ) (a : ℝ) (strict : Bool) : Set ℝ :=
  {y | y = 0 ∨ (1 < y ∧ if strict then a < primeCurve m k y else a ≤ primeCurve m k y)}

def primeEnd (m k : ℕ) (a : ℝ) (strict : Bool) := sSup (primeRange m k a strict)

variable {m k : ℕ} {a c x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ} {strict : Bool}

theorem primeRange_upper (hm : 0 < m) (hc : 1 < c)
    (ht : primeCurve m k c < a) (strict : Bool) :
    c ∈ upperBounds (primeRange m k a strict) := by
  intro y hy
  rcases hy with rfl|⟨_,h⟩
  · linarith
  by_contra! h'
  have hu := (primeCurve_anti hm k hc h'.le).trans_lt ht
  split at h <;> linarith

theorem primeRange_lower (hc : 1 < c) (ht : a < primeCurve m k c) (strict : Bool) :
    c ∈ primeRange m k a strict := by
  refine Or.inr ⟨hc,?_⟩
  split <;> linarith

theorem primeEnd_nonneg (m k : ℕ) (a : ℝ) (strict : Bool) :
    0 ≤ primeEnd m k a strict := by
  unfold primeEnd
  by_cases h : BddAbove (primeRange m k a strict)
  · exact le_csSup h (Or.inl rfl)
  · rw [Real.sSup_of_not_bddAbove h]

theorem Regime.end_upper (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (hc : x/a < c) (strict : Bool) :
    ∀ᶠ i in atTop, c*scale (M i) ∈ upperBounds (primeRange (M i) (K i) (A i) strict) := by
  have hc0 := (div_nonneg h.nonneg ha0.le).trans_lt hc
  have hx : x/c < a := (div_lt_iff₀ hc0).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ha0).mp hc)
  filter_upwards [h.blocks.eventually_gt_atTop 0,
    ((scale_atTop.comp h.blocks).const_mul_atTop hc0).eventually_gt_atTop 1,
    (curve_limit h.blocks h.limit hc0).eventually_lt ha hx] with i hi h1 ht
  exact primeRange_upper hi h1 ht strict

theorem Regime.end_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (strict : Bool) :
    Tendsto (fun i => primeEnd (M i) (K i) (A i) strict / scale (M i)) atTop (𝓝 (x/a)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    by_cases hn : l < 0
    · filter_upwards [h.blocks.eventually_gt_atTop 0] with i hi
      exact hn.trans_le (div_nonneg (primeEnd_nonneg _ _ _ _) (scale_pos hi).le)
    obtain ⟨c,hlc,hc⟩ := exists_between hl
    have hc0 := (le_of_not_gt hn).trans_lt hlc
    have hx : a < x/c := (lt_div_iff₀ hc0).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ha0).mp hc)
    filter_upwards [h.blocks.eventually_gt_atTop 0,
      ((scale_atTop.comp h.blocks).const_mul_atTop hc0).eventually_gt_atTop 1,
      ha.eventually_lt (curve_limit h.blocks h.limit hc0) hx,
      h.end_upper ha ha0 (lt_add_one (x/a)) strict] with i hi h1 ht hu
    exact hlc.trans_le ((le_div_iff₀ (scale_pos hi)).mpr
      (le_csSup ⟨_,hu⟩ (primeRange_lower h1 ht strict)))
  · intro u hu
    obtain ⟨c,hc,hcu⟩ := exists_between hu
    filter_upwards [h.blocks.eventually_gt_atTop 0,h.end_upper ha ha0 hc strict] with i hi hb
    exact lt_of_le_of_lt ((div_le_iff₀ (scale_pos hi)).mpr
      (csSup_le ⟨0,Or.inl rfl⟩ hb)) hcu

theorem Regime.end_asymptotic (h : Regime M K x) (hx : 0 < x)
    (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a) (strict : Bool) :
    Tendsto (fun i => primeEnd (M i) (K i) (A i) strict / (x * scale (M i) / a))
      atTop (𝓝 1) := by
  have he := (h.end_limit ha ha0 strict).div_const (x/a)
  rw [div_self (div_pos hx ha0).ne'] at he
  refine he.congr fun i => ?_
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  ring

end
end Arithmetic
