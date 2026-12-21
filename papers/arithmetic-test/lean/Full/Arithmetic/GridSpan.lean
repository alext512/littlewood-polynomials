import Arithmetic.Columns
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A finite sequence lies in a given span exactly when its column sums
annihilate the common kernel. Work over an arbitrary field. -/
namespace Arithmetic.Grid
open Finset Polynomial
noncomputable section

variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}

def InSpan (n : ℕ) (rows : ι → ℕ → K) (u : ℕ → K) : Prop :=
  ∃ c : ι → K, ∀ j < n, u j = ∑ t, c t * rows t j

def dot (n : ℕ) (w u : ℕ → K) : K := ∑ j ∈ range n, w j * u j

def functional (n : ℕ) (u : ℕ → K) : K[X] →ₗ[K] K :=
  ∑ j ∈ range n, u j • lcoeff K j

theorem functional_apply (u : ℕ → K) (P : K[X]) :
    functional n u P = dot n P.coeff u := by
  simp only [functional,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    lcoeff_apply,dot]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem functional_point (u : ℕ → K) {j : ℕ} (hj : j < n) :
    functional n u (X^j) = u j := by
  simp [functional_apply,dot,coeff_X_pow,hj]

theorem dot_span {rows : ι → ℕ → K} {u w : ℕ → K} (hu : InSpan n rows u)
    (hw : ∀ t, dot n w (rows t) = 0) : dot n w u = 0 := by
  obtain ⟨c,hc⟩ := hu
  calc
    _ = ∑ j ∈ range n, ∑ t, c t * (w j * rows t j) := by
      apply sum_congr rfl
      intro j hj
      rw [hc _ (mem_range.mp hj),mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ t, c t * dot n w (rows t) := by
      rw [sum_comm]
      simp only [dot,mul_sum]
    _ = _ := by simp [hw]

theorem span_iff {rows : ι → ℕ → K} {u : ℕ → K} :
    InSpan n rows u ↔ ∀ w : ℕ → K, (∀ t, dot n w (rows t) = 0) → dot n w u = 0 := by
  refine ⟨fun h _ => dot_span h,fun h => ?_⟩
  let L : ι → K[X] →ₗ[K] K := fun t => functional n (rows t)
  have he : ⨅ t, LinearMap.ker (L t) ≤ LinearMap.ker (functional n u) := by
    intro P hP
    rw [LinearMap.mem_ker,functional_apply]
    apply h
    intro t
    rw [← functional_apply]
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hP t)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (mem_span_of_iInf_ker_le_ker he)
  refine ⟨c,fun j hj => ?_⟩
  have e := LinearMap.congr_fun hc (X^j)
  simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,functional_point _ hj] at e
  exact e.symm

theorem drive_word (w u : ℕ → K) (hn : 0 < n) :
    drive (wordPoly K n w) u 0 = dot n w u := by
  rw [drive_range _ _ _ ((word_degree n w).trans_lt (by omega : n-1 < n)),dot]
  exact sum_congr rfl fun _ hj => by rw [word_coeff _ (mem_range.mp hj),zero_add]

theorem recurs_iff {P : K[X]} {u : ℕ → K} :
    Recurs n P u ↔ ∀ w : ℕ → K, P ∣ wordPoly K n w → dot n w u = 0 := by
  constructor
  · intro hu w hw
    by_cases hn : 0 < n
    · rw [← drive_word _ _ hn]
      exact hu.vanishes _ ((word_degree _ _).trans_lt (by omega)) hw
    · simp [dot,Nat.eq_zero_of_not_pos hn]
  · intro h
    apply Vanishes.recurs
    intro Q hQ hd
    rw [drive_range _ _ _ hQ]
    simp only [zero_add]
    apply h Q.coeff
    rwa [word_of_coeff (by omega) (by omega : Q.natDegree ≤ n-1)]

theorem recurs_span {rows : ι → ℕ → K} {u : ℕ → K} {P : K[X]}
    (h : ∀ w : ℕ → K, P ∣ wordPoly K n w ↔ ∀ t, dot n w (rows t) = 0) :
    Recurs n P u ↔ InSpan n rows u := by
  simp only [recurs_iff,h,span_iff]

theorem span_cast {rows : ι → ℕ → ℤ} {u : ℕ → ℝ} :
    InSpan n (fun t j => (rows t j:ℝ)) u ↔
      InSpan n (fun t j => (rows t j:ℂ)) (fun j => (u j:ℂ)) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun t => (c t:ℂ),fun j hj => ?_⟩
    simpa using congrArg Complex.ofReal (hc j hj)
  · rintro ⟨c,hc⟩
    refine ⟨fun t => (c t).re,fun j hj => ?_⟩
    have e := congrArg Complex.re (hc j hj)
    simpa [Complex.re_sum,Complex.mul_re] using e

theorem recurs_map {L : Type} [Field L] (f : K →+* L)
    {P : K[X]} {u : ℕ → K} :
    Recurs n (P.map f) (fun j => f (u j)) ↔ Recurs n P u := by
  simp only [Recurs,natDegree_map_eq_of_injective f.injective,drive_map,map_eq_zero]

end
end Arithmetic.Grid
