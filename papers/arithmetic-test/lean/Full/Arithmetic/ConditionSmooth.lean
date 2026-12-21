import Arithmetic.InteriorMass

/-! Smoothing the residue functions preserves their bound, with explicitly
controlled Legendre cost. The probability in (64) supplies the slack. -/
namespace Arithmetic.ContinuousTime
open Finset Legendre Filter
open Residues (mean)
noncomputable section

def smoothed (d : ℝ) (F : Profile) : Profile := fun r => smooth d (F r)

def CostBound (m : ℕ) :=
  ∀ k i, k ≤ cap m → i ≤ k → ∀ d : ℝ, 0 < d → d < 1/2 → ∀ f, OnUnit f 1 →
    |coefficient (smooth d f) i - coefficient f i| ≤ scale m^52*d^2

variable {J L M p m n k : ℕ} {a d B E : ℝ} {F : Profile} {s : Finset ℕ}
    {H : Polynomial ℤ}

theorem cost_bound : ∀ᶠ m in atTop, CostBound m :=
  uniform_cost.mono fun _ h k i hk hi d hd hu => (h k i hk hi d hd hu).2

theorem RegularProfile.smoothed_bound (h : RegularProfile J F B) (hd : 0 < d) :
    RegularProfile J (smoothed d F) B :=
  ⟨h.pos,h.per.comp (smooth d),fun r _ => (h.all r).averaged hd⟩

theorem smooth_spectrum (hm : CostBound m) (hk : k ≤ cap m) (h : RegularProfile J F 1)
    (hd : 0 < d) (hu : d < 1/2) {i : ℕ} (hi : i ≤ k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖spectrum J (smoothed d F) z i - spectrum J F z i‖ ≤ scale m^52*d^2 := by
  have hp := h.pos
  rw [spectrum,spectrum,← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib,
    div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (scale m^52*d^2) ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul,mul_comm]))
  intro r _
  rw [← sub_mul,norm_mul,norm_pow,hz,one_pow,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact hm k i hk hi d hd hu _ (h.all r)

theorem Approximation.smooth (hf : Approximation m n k J s H F E) (hm : CostBound m)
    (hs : Roster m k s) (h : RegularProfile J F 1) (hd : 0 < d) (hu : d < 1/2) :
    Approximation m n k J s H (smoothed d F) (E + scale m^52*d^2) := by
  intro z i hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hf _ _ hi) ?_)
  obtain ⟨q,hq,hz,hi⟩ := hi
  rw [norm_sub_rev]
  exact smooth_spectrum hm hs.bound h hd hu (Nat.le_of_lt_succ (hi.trans_le (depth_le m k q)))
    (hz.norm'_eq_one (hs.index hq).ne')

theorem smooth_probability (h : RegularProfile J F 1) (hd : 0 < d) (hu : d < 1/2)
    (ha : d ≤ a/32) :
    (d/4)*probability J (means F) a ≤ slack J (smoothed d F) := by
  rw [probability,← mul_mean]
  refine mean_le fun i _ => ?_
  refine le_trans ?_ (fifty_five (h.all i) hd hu)
  unfold interior means
  split_ifs with he
  · rw [min_eq_left (ha.trans he),mul_one]
    linarith
  · rw [mul_zero]
    exact mul_nonneg (by norm_num) (le_min hd.le (sub_nonneg.mpr (h.all i).mean_le))

theorem sixty_five (h : RegularProfile J F 1) (hd : 0 < d) (hu : d < 1/2)
    (ha : d ≤ a/32) (hp : 1/(2*(L:ℝ)) ≤ probability J (means F) a) :
    d/(8*(L:ℝ)) ≤ slack J (smoothed d F) := by
  have he : d/(8*(L:ℝ)) = d/4*(1/(2*(L:ℝ))) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans (smooth_probability h hd hu ha)

end
end Arithmetic.ContinuousTime
