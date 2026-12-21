import Arithmetic.ConditionMotion

/-! Move the core residue by dM for an independent d modulo the prime.
The primitive phase is orthogonal to the new coordinate. -/
namespace Arithmetic.ContinuousTime
open Finset
open Residues (mean)
noncomputable section

def separation (M : ℕ) (u : ℕ → ℝ) (d r : ℕ) := |u r - u (r+d*M)|
def pairMean (p L M : ℕ) (u : ℕ → ℝ) := mean p fun d => mean L (separation M u d)

variable {p J L M : ℕ} {u : ℕ → ℝ} {z : ℂ} {F : Profile}

theorem spectrum_zero (L : ℕ) (F : Profile) (z : ℂ) :
    spectrum L F z 0 = harmonic L (means F) z / L := by
  simp only [spectrum,coefficient,weight_zero,mul_one,harmonic,means,timeMean]

theorem phase_shift (h : Function.Periodic u L) (hz : z^L = 1) (hw : ‖z‖ = 1) (d : ℕ) :
    ‖harmonic L u z‖ * ‖z^d-1‖ ≤ motion L d u := by
  have hh : Function.Periodic (fun j => (u j:ℂ)*z^j) L :=
    fun j => by dsimp only; rw [h _,pow_add,hz,mul_one]
  have he : harmonic L u z * (z^d-1) =
      ∑ j ∈ range L, ((u j:ℂ)-u (j+d))*z^(j+d) := by
    simp only [harmonic,mul_sub,mul_one,sum_mul,sub_mul,sum_sub_distrib,← mul_assoc]
    rw [period_sum hh d]
    exact congrArg (· - harmonic L u z) (sum_congr rfl fun j _ => by rw [mul_assoc,pow_add])
  rw [← norm_mul,he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun _ _ => by
    rw [norm_mul,norm_pow,hw,one_pow,mul_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs]
    rfl

theorem uniform_phase (hp : 0 < p) (hz : IsPrimitiveRoot z p) (hm : ¬p ∣ M) :
    1 ≤ mean p (fun d => ‖z^(d*M)-1‖) := by
  have hn : z^M ≠ 1 := mt (hz.dvd_of_pow_eq_one _) hm
  have he : ∑ d ∈ range p, z^(d*M) = 0 := by
    simp only [pow_mul' z _ M]
    rw [geom_sum_eq hn,pow_right_comm,hz.pow_eq_one,one_pow,sub_self,zero_div]
  have hu := norm_sum_le (range p) (fun d => z^(d*M)-1)
  rw [sum_sub_distrib,he,sum_const,card_range,nsmul_one,zero_sub,norm_neg,
    Complex.norm_natCast] at hu
  rw [mean,le_div_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
  exact hu

theorem resample_lower (h : Function.Periodic u L) (hp : 0 < p) (hz : IsPrimitiveRoot z p)
    (hl : p ∣ L) (hm : ¬p ∣ M) :
    ‖harmonic L u z / L‖ ≤ pairMean p L M u := by
  rw [norm_div,Complex.norm_natCast]
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ ‖harmonic L u z‖ / (L:ℝ))
    (uniform_phase hp hz hm)).trans ?_
  rw [← mul_mean,pairMean]
  refine mean_le fun d _ => ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (phase_shift h ((hz.pow_eq_one_iff_dvd _).mpr hl) (hz.norm'_eq_one hp.ne') (d*M))
    (Nat.cast_nonneg _)

theorem RegularProfile.resample_upper (h : RegularProfile J F 1) (hp : 0 < p) (hl : L ∣ J)
    (hm : M ∣ J) :
    pairMean p L M (projectRow J L (means F)) ≤ 4 * slack M (condition J M F) := by
  rw [pairMean,← mean_const hp (4 * slack M (condition J M F))]
  refine mean_le fun d _ => ?_
  have hi := motion_single h.periodic_means h.pos hl hm d
  have hu : 2 * spread J (means F) (projectRow J M (means F)) ≤
      4 * slack M (condition J M F) := by linarith only [h.spread_condition hm]
  exact hi.trans hu

theorem pair_cap (hp : 0 < p) (hl : 0 < L) (M : ℕ) (u : ℕ → ℝ)
    {d r : ℕ} (hd : d < p) (hr : r < L) :
    separation M u d r ≤ (L:ℝ)*p*pairMean p L M u := by
  rw [mul_assoc]
  refine (mean_single (u := separation M u d) hl (fun j _ => abs_nonneg _) hr).trans ?_
  exact mul_le_mul_of_nonneg_left (mean_single hp
    (fun j _ => mean_nonneg (u := separation M u j) (fun i _ => abs_nonneg _)) hd)
    (Nat.cast_nonneg _)

end
end Arithmetic.ContinuousTime
