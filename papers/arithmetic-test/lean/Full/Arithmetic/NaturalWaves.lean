import Arithmetic.PaddedExpansion
import Arithmetic.GridSpan

/-! Any collection of coefficient polynomials yields a global solution.
Conversely a grid solution of the layer recurrence extends in this form. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D n : ℕ} {f p : ℕ → ℕ} {v : ℕ → ℂ} {c : Coeffs D f}

def values (c : Coeffs D f) := fun j : ℕ => continuation c j

theorem on_grid (c : Coeffs D f) (j : ℕ) :
    values c j = ∑ t : Root D, ∑ i : Fin (f t.1), c t i * oscillation (rate t) i j := by
  simp only [values,continuation,component,zpow_natCast,Int.cast_natCast,eval_finset_sum,
    mul_sum,eval_mul,eval_C,eval_pow,eval_X,oscillation]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem generated (c : Coeffs D f) : Expanded (values c) c := by
  intro P
  simp only [pair,drive_range P _ _ (Nat.lt_succ_self _),on_grid,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Expanded.kills (hc : Expanded v c) : drive ((layers D f).map toC) v = 0 := by
  funext j
  have he := hc (X^j * (layers D f).map toC)
  rw [drive_mul,drive_Xpow,zero_add] at he
  rw [he,Pi.zero_apply]
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro i _
  have hd := dvd_mul_of_dvd_right (layers_root t.1.property (primitive t) f) (X^j)
  rw [(pair_dvd (rate_ne t) _ _).mp hd i i.isLt,mul_zero]

theorem layer_test (n D : ℕ) (f : ℕ → ℕ) (w : ℕ → ℂ) :
    (layers D f).map toC ∣ wordPoly ℂ n w ↔
      ∀ t : Mode D f, Grid.dot n w (oscillation (rate t.1) t.2) = 0 := by
  have e (t : Mode D f) : Grid.dot n w (oscillation (rate t.1) t.2) =
      pair (wordPoly ℂ n w) (rate t.1) t.2 := by
    simp only [Grid.dot,oscillation,pair_word,mul_assoc]
  simp only [e]
  constructor
  · intro hd t
    exact (pair_dvd (rate_ne t.1) _ _).mp
      ((layers_root t.1.1.property (primitive t.1) f).trans hd) _ t.2.isLt
  · intro h
    simp only [layers,Polynomial.map_prod,Polynomial.map_pow,map_cyclotomic]
    apply prod_dvd_of_coprime
    · exact fun _ _ _ _ hne => (cycloC_coprime hne).pow
    · intro d hd
      have hp : 0 < d := (mem_Icc.mp hd).1
      apply (cycloC_pair hp _ _).mpr
      intro z hz i hi
      exact h ⟨⟨⟨d,hd⟩,⟨z,(mem_primitiveRoots hp).mpr hz⟩⟩,⟨i,hi⟩⟩

theorem finite_decompose (h : Recurs n ((layers D f).map toC) v) :
    ∃ c : Coeffs D f, ∀ i < n, values c i = v i := by
  obtain ⟨c,hc⟩ := (Grid.recurs_span (layer_test n D f)).mp h
  refine ⟨fun t i => c ⟨t,i⟩,fun i hi => ?_⟩
  rw [on_grid,hc i hi]
  conv_rhs => rw [Fintype.sum_sigma]

end
end Arithmetic.Harmonic
