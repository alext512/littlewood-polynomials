import Arithmetic.ConditionSmooth

/-! The missing coordinate, conditioned on the core, forces variation.
This finite version uses the chosen error bounds before taking limits. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre
noncomputable section

variable {J L M p m n k : ℕ} {a d E : ℝ} {F : Profile} {s : Finset ℕ}
    {H : Polynomial ℤ}

theorem sixty_two (h : RegularProfile J F 1) (hl : L ∣ J) (hM : M ∣ J)
    (hpL : p ∣ L) (hpM : ¬p ∣ M) (hp : Lone p s) (hs : Roster m k s)
    (hn : InBlock m n) (hpn : ¬p ∣ n) (ha : Parity n (orderPoly m k) (listPoly s) H)
    (hf : Approximation m n k J s H F E) (he : E ≤ sizeAt m (ratio m k p - 1) / 4) :
    sizeAt m (ratio m k p - 1) / 4 ≤ pairMean p L M (projectRow J L (means F)) ∧
      pairMean p L M (projectRow J L (means F)) ≤ 4 * slack M (condition J M F) := by
  refine ⟨?_,h.resample_upper hp.prime.pos hl hM⟩
  obtain ⟨z,hz,hz'⟩ := hp.normalized_lower hs hn hpn ha
  have hi : Sampled m k s z 0 := by
    refine ⟨p,mem_insert_of_mem hp.mem,hz,?_⟩
    rw [Grid.depth,if_neg hp.prime.ne_one]
    exact Nat.succ_pos _
  have h₁ := hf _ _ hi
  have h₂ := norm_sub_norm_le (required m n k H z 0) (spectrum J F z 0)
  have h₃ : sizeAt m (ratio m k p - 1) / 4 ≤ ‖spectrum J F z 0‖ := by
    linarith only [h₁,h₂,he,hz']
  rw [← h.condition_spectrum hl ((hz.pow_eq_one_iff_dvd L).mpr hpL),spectrum_zero,
    h.condition_means] at h₃
  exact h₃.trans (resample_lower (project_periodic h.periodic_means L) hp.prime.pos hz hpL hpM)

theorem variation_slack (h : RegularProfile J F 1) (hl : L ∣ J) (hM : M ∣ J)
    (hpL : p ∣ L) (hpM : ¬p ∣ M) (hp : Lone p s) (hs : Roster m k s)
    (hn : InBlock m n) (hpn : ¬p ∣ n) (ha : Parity n (orderPoly m k) (listPoly s) H)
    (hf : Approximation m n k J s H F E) (he : E ≤ sizeAt m (ratio m k p - 1) / 4)
    (hd : 0 < d) (hu : d < 1/2) (hd' : d ≤ sizeAt m (ratio m k p - 1) / 32)
    (hh : slack L (condition J L F) < sizeAt m (ratio m k p - 1) / 256)
    (hh' : (L:ℝ)*p*(4*slack M (condition J M F)) ≤ 1/2) :
    d/(8*(L:ℝ)) ≤ slack J (smoothed d F) := by
  obtain ⟨hb,hb'⟩ := sixty_two h hl hM hpL hpM hp hs hn hpn ha hf he
  refine sixty_five h hd hu hd'
    (sixty_four h.periodic_means h.mean_bound (project_periodic h.periodic_means L)
      hl h.pos hp.prime.pos (sizeAt_pos _ _) hb ?_ ?_)
  · linarith only [h.spread_condition hl,hh]
  · exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans hh'

end
end Arithmetic.ContinuousTime
