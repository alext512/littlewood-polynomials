import Symmetry.Frequency
import Symmetry.Energy

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A single bias meeting the finite Fourier test at every frequency. -/

variable {t s k L Z n : ℕ} {w : Seq ℝ}

theorem close_frequency (h : Frame t s k L Z n) (b : Means n s k Z w)
    (a : Biased.Mode k (n^(k+1)))
    (e : Biased.energy (first n w) (first n (remainder a)) ≤
      k * Real.log ((n^(k+1):ℕ):ℝ)) :
    Biased.Tested (first n w) (first n (remainder a)) (first n (nearest a)) := by
  let u := remainder a
  have E : (∑ i ∈ range n, Biased.variance (w i) * (u i)^2) ≤
      k * Real.log ((n^(k+1):ℕ):ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact e
  have sq := square_bound h b E
  obtain ⟨H,m,d⟩ := h.integer
  obtain ⟨small,par⟩ := even_phase h.toSetup b m d (phase_plain a)
    (fun j _ => nearest_bound a j) sq
  refine ⟨fun i => tiny_square h.positive _ _ (small _ i.isLt),?_,?_⟩
  · have c := tiny_cubic h.toSetup b small sq
    rw [← Fin.sum_univ_eq_sum_range] at c
    exact c
  · rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at par
    exact par

theorem test (h : Frame t s k L Z n) (b : Means n s k Z w) :
    Biased.Test (Orbit.powers n k) (first n w) (rounds n k (n^(k+1))) := by
  refine ⟨power_budget h.big _,fun i => (b.bound i.val).trans (by norm_num),?_,?_⟩
  · intro a i
    rw [residual_eq]
    exact nearest_bound a i.val
  · intro a
    rw [residual_eq]
    exact close_frequency h b a

theorem has_signs (h : Frame t s k L Z n) : Obstruction.Attainable n k := by
  obtain ⟨w,b⟩ := h.means
  obtain ⟨x,yes,_⟩ := Biased.support (modulus_two h.big _) h.k_pos (test h b)
  exact ⟨Orbit.decode x,Orbit.signs_decode x,Orbit.zero_iff.mp yes⟩

theorem count_signs (h : Frame t s k L Z n) {S : Obstruction.Search.Choice}
    (a : S ∈ Obstruction.candidates) : 2^(n/8) ≤ (Orbit.profileWords n s S).card := by
  have eq := h.order
  subst k
  obtain ⟨w,b⟩ := h.means
  exact Orbit.many h.layout (modulus_two h.big _) (fun i => b.bound i.val) (test h b)
    h.positive h.lower h.upper (le_trans (by omega) h.k_size) le_rfl a

end

end Symmetry
