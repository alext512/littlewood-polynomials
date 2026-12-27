import Arithmetic.Weight

namespace Arithmetic.Fourier
open Finset Biased
noncomputable section

variable {m b k L : ℕ} {w : Bias m} {δ C : ℝ} {S T : Finset (Sample m)}

theorem quarter (hL : 0 < L) (k : ℕ) :
    1/2 * ((L:ℝ)^k)⁻¹ / 2 = Real.exp (-(Real.log 4 + k * Real.log L)) := by
  rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 4),
    Real.exp_nat_mul,Real.exp_log (by positivity)]
  rw [mul_inv]
  ring

theorem count_bound (hL : 0 < L) (hδ : 0 < δ) (hw : ∀ i, |w i| ≤ 1 - δ)
    (hs : 1/2 * ((L:ℝ)^k)⁻¹ ≤ ∑ f ∈ S, weight w f)
    (ht : ∑ f ∈ S \ T, weight w f ≤ Real.exp (-(Real.log 4 + k * Real.log L)))
    (hcost : Real.log 4 + k * Real.log L + C ≤ δ * m / 2) :
    Real.exp C ≤ (T.card : ℝ) := by
  rw [← quarter hL] at ht
  have h := count_transfer hδ.le hw hs ht
  rw [quarter hL] at h
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-δ/2*m))
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (by linarith)).trans h

theorem count_all (hL : 0 < L) (hδ : 0 < δ) (hw : ∀ i, |w i| ≤ 1 - δ)
    (hs : 1/2 * ((L:ℝ)^k)⁻¹ ≤ ∑ f ∈ S, weight w f)
    (hcost : Real.log 4 + k * Real.log L + C ≤ δ * m / 2) :
    Real.exp C ≤ (S.card : ℝ) :=
  count_bound hL hδ hw hs (by simp [Real.exp_nonneg]) hcost

def asymmetric (b j : ℕ) (S : Finset (Sample (b+b))) : Finset (Sample (b+b)) := by
  classical
  exact S.filter fun f => ¬Mirror (b+b) j (signs f)

theorem mem_asymmetric {j : ℕ} {f : Sample (b+b)} {S : Finset (Sample (b+b))} :
    f ∈ asymmetric b j S ↔ f ∈ S ∧ ¬Mirror (b+b) j (signs f) := by
  classical
  exact mem_filter

theorem count_asymmetric {w : Bias (b+b)} {S : Finset (Sample (b+b))}
    (hL : 0 < L) (hδ : 0 < δ) (hw : ∀ i, |w i| ≤ 1 - δ)
    (hs : 1/2 * ((L:ℝ)^k)⁻¹ ≤ ∑ f ∈ S, weight w f) (hc : 0 ≤ C)
    (hcost : Real.log 4 + k * Real.log L + C ≤ δ * b / 2) (j : ℕ) :
    Real.exp C ≤ ((asymmetric b j S).card : ℝ) := by
  apply count_bound hL hδ hw hs
  · apply le_trans (mirror_mass (k := j) hδ.le hw _ ?_)
    · exact Real.exp_le_exp.mpr (by linarith)
    · intro f hf
      obtain ⟨hfs,hfa⟩ := mem_sdiff.mp hf
      exact of_not_not fun h => hfa (mem_asymmetric.mpr ⟨hfs,h⟩)
  · push_cast
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg b (α := ℝ))]

end
end Arithmetic.Fourier
