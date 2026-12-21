import Arithmetic.GridMatching

/-! Derivation of (14) from Lemma 2 in each reflection convention. -/
namespace Arithmetic.Grid
open Finset Polynomial Fourier
noncomputable section

variable {m n k b : ℕ} {a : ℝ} {w : ℕ → ℝ} {H : ℤ[X]}

theorem close_full (hs : Roster m k (retained m k a)) (hc : CloseGrid m n k a)
    (hH : H.natDegree < n)
    (hd : (strongPoly m k).map toReal ∣ wordPoly ℝ n w - H.map toReal) :
    LocalFourier.CloseRows (LocalFourier.modulus m k) (modeCost m k (retained m k a))
      (delta m a / 16) (table hs n) (restrictTo n H.coeff) (restrictTo n w) := by
  intro v hv
  have he : ∑ i ∈ range n, (centeredGrid (phase hs v) i)^2 ≤
      4 * modeCost m k (retained m k a) / (delta m a / 16) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [← u_full]
    exact hv.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (modeCost_pos _ _ _).le)
      (div_pos (delta_pos _ _) (by norm_num)).le)
  obtain ⟨hl,hu⟩ := centered_close hc (phase_span hs v n) he
  refine ⟨fun i => by rw [u_full]; exact hl _ i.isLt,?_⟩
  have h := match_dot hH hd ((enlarged_span_iff hs _).mp hu)
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [u_full,restrictTo] using h

theorem close_paired (hs : Roster m k (retained m k a)) (hc : CloseGrid m (b+b) k a)
    (hH : H.natDegree < b+b) (h : Mirror (b+b) k H.coeff) (hw : Reflects (b+b) k w)
    (hd : (strongPoly m k).map toReal ∣ wordPoly ℝ (b+b) w - H.map toReal) :
    LocalFourier.CloseRows (LocalFourier.modulus m k) (modeCost m k (retained m k a))
      (delta m a / 16) (folded hs b) (restrictTo b H.coeff) (restrictTo b w) := by
  intro v hv
  have he : ∑ i ∈ range (b+b), (centeredGrid (pairedPhase hs v b) i)^2 ≤
      4 * modeCost m k (retained m k a) / (delta m a / 16) := by
    rw [paired_squares]
    refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq ?_)
    ring
  obtain ⟨hl,hu⟩ := centered_close hc (paired_span hs v b) he
  have hr : Reflects (b+b) k (centeredGrid (pairedPhase hs v b)) := by
    intro i hi
    rw [centeredGrid,phase_reflects hs v b i hi,center_sign k (no_tie (hl i hi))]
    rfl
  refine ⟨fun i => by rw [u_paired]; exact hl _ (by omega),?_⟩
  have heq := recurs_match hH hd ((enlarged_span_iff hs _).mp hu)
  rw [sum_reflects hw hr,sum_reflects ((reflects_iff _).mpr h).cast hr] at heq
  simp only [u_paired,restrictTo,mul_sub,sum_sub_distrib]
  simp only [mul_comm (centeredGrid _ _)]
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) heq)

end
end Arithmetic.Grid
