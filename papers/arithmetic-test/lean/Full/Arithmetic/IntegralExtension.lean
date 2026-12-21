import Arithmetic.Continuation

/-! A unit constant term propagates integrality backwards one site at
a time. The resulting integer sequence agrees with the spectral formula
everywhere and satisfies every stretched annihilator. -/
namespace Arithmetic.Harmonic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {D : ℕ} {f : ℕ → ℕ} {g : ℕ → ℤ} {c : Coeffs D f} {A : ℤ[X]}

theorem extend_integral {V : ℤ → ℂ} (ha : |(A.coeff 0:ℝ)| = 1)
    (hv : ∀ x, twoSided (A.map toC) V x = 0)
    (hg : ∀ j : ℕ, V j ∈ toC.range) (x : ℤ) : V x ∈ toC.range := by
  suffices hh : ∀ n : ℕ, ∀ i : ℤ, -(n:ℤ) ≤ i → V i ∈ toC.range by
    exact hh x.natAbs x (by omega)
  intro n
  induction n with
  | zero =>
    intro i hi
    rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega)]
    exact hg _
  | succ n ih =>
    intro i hi
    have e := hv i
    rw [twoSided,Finset.sum_range_succ',coeff_map,Nat.cast_zero,add_zero] at e
    have hsum : ∑ j ∈ range (A.map toC).natDegree,
        (A.map toC).coeff (j+1) * V (i+↑(j+1:ℕ)) ∈ toC.range := by
      apply toC.range.sum_mem
      intro j _
      rw [coeff_map]
      exact mul_mem (RingHom.mem_range.mpr ⟨_,rfl⟩) (ih _ (by omega))
    have h : toC (A.coeff 0) * V i ∈ toC.range := by
      rw [eq_neg_of_add_eq_zero_right e]
      exact neg_mem hsum
    have he : |A.coeff 0| = 1 := by exact_mod_cast ha
    rcases (abs_eq (by norm_num : (0:ℤ) ≤ 1)).mp he with he|he
    · simpa only [he,_root_.map_one,one_mul] using h
    · rw [he,_root_.map_neg,_root_.map_one,neg_one_mul] at h
      simpa only [neg_neg] using neg_mem h

theorem Expanded.integral (hc : Expanded (intSeq g) c) (ha : |(A.coeff 0:ℝ)| = 1)
    (hg : Symmetry.act A g = 0) :
    ∃ G : ℤ → ℤ, (∀ j : ℕ, G j = g j) ∧ ∀ x : ℤ, (G x:ℂ) = continuation c x := by
  have he := (minimal_dvd _ _).mp (minimal_int g A hg)
  have h (x : ℤ) : ∃ z : ℤ, (z:ℂ) = continuation c x := by
    apply (RingHom.mem_range (f := toC)).mp
    apply extend_integral ha (hc.transport he) _ x
    exact fun j => RingHom.mem_range.mpr ⟨g j,(hc.start j).symm⟩
  choose G hG using h
  refine ⟨G,fun j => ?_,hG⟩
  have hh : (G j:ℂ) = (g j:ℂ) := (hG j).trans (hc.start j)
  exact_mod_cast hh

end
end Arithmetic.Harmonic
