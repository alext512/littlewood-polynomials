import Arithmetic.ResidueProjection

/-! Conditional variation on the actual product, and its consequences
for the time means. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset
open Residues (mean)
noncomputable section

def diffTime (F G : Profile) : Profile := fun r t => |F r t-G r t|
def variation (J : ℕ) (F G : Profile) := mean J (means (diffTime F G))
def spread (J : ℕ) (u v : ℕ → ℝ) := mean J (fun r => |u r - v r|)

variable {J L M : ℕ} {F G : Profile} {B C : ℝ}

theorem reduce_slack (hp : Function.Periodic F L) (hl : L ∣ J) (hj : 0 < J) :
    slack J F = slack L F :=
  mean_reduce (hp.comp deficit) hl hj

theorem RegularProfile.mean_bound (h : RegularProfile J F B) (r : ℕ) :
    |means F r| ≤ B := (h.all r).mean_le

theorem RegularProfile.fifty_nine (h : RegularProfile J F 1) (hl : L ∣ J) :
    variation J F (condition J L F) ≤ 2 * slack L (condition J L F) := by
  let G := condition J L F
  have hg := h.conditioned (Nat.pos_of_dvd_of_pos hl h.pos)
  have he (r : ℕ) (_ : r < J) : IntervalIntegrable (diffTime F G r) volume 0 1 :=
    ((h.all r).integrable.sub (hg.all r).integrable).abs
  have hu (r : ℕ) (_ : r < J) : IntervalIntegrable (spare G r) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_const 1).sub (hg.all r).integrable.abs
  rw [← reduce_slack hg.per hl h.pos]
  change mean J (fun r => timeMean (diffTime F G r)) ≤ 2*mean J (fun r => timeMean (spare G r))
  rw [← integral_mean he,← integral_mean hu,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (integrable_mean he)
    ((integrable_mean hu).const_mul _) ?_
  intro t ht
  simp only [mean,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (project_distance (h.at_time t) h.pos (fun i _ => (h.all i).bound _ ht) hl) (Nat.cast_nonneg _)

theorem spread_le (h : RegularProfile J F B) (hg : RegularProfile L G C) :
    spread J (means F) (means G) ≤ variation J F G := by
  refine mean_le fun r _ => ?_
  rw [means,means,timeMean,timeMean,← intervalIntegral.integral_sub (h.all r).integrable
    (hg.all r).integrable]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

theorem RegularProfile.spread_condition (h : RegularProfile J F 1) (hl : L ∣ J) :
    spread J (means F) (projectRow J L (means F)) ≤ 2*slack L (condition J L F) := by
  rw [← h.condition_means]
  exact (spread_le h (h.conditioned (Nat.pos_of_dvd_of_pos hl h.pos))).trans (h.fifty_nine hl)

theorem Approximation.conditioned {m n k : ℕ} {s t : Finset ℕ}
    {H : Polynomial ℤ} {E : ℝ} (hf : Approximation m n k J s H F E)
    (h : RegularProfile J F B) (hl : L ∣ J) (hs : t ⊆ s) (ht : ∀ d ∈ t, d ∣ L) :
    Approximation m n k L t H (condition J L F) E := by
  intro z i hi
  obtain ⟨d,hd,hz,hi⟩ := hi
  rw [h.condition_spectrum hl (fixed ht hd hz.pow_eq_one)]
  exact hf _ _ ⟨d,insert_subset_insert 1 hs hd,hz,hi⟩

end
end Arithmetic.ContinuousTime
