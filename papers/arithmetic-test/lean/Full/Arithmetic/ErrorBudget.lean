import Arithmetic.RatePowers

/-! A sufficient tolerance for arbitrary moment data in (52). Only
the exponent 10 is needed in the little-o hypothesis. -/
namespace Arithmetic.ContinuousTime
open Filter Finset Asymptotics
open scoped Topology
noncomputable section

def tolerance : ℝ := (336*8*2^10:ℝ)⁻¹

variable {m n J k : ℕ} {a x θ ρ E : ℝ} {M K N H : ℕ → ℕ} {e : ℕ → ℝ}

theorem tolerance_pos : 0 < tolerance := by unfold tolerance; positivity

theorem error_small (hm : 0 < m) (hr : 0 ≤ ρ)
    (he : E ≤ tolerance * (ρ * scale m ^ (-(10:ℝ)))) :
    336*(m:ℝ)^10*E ≤ ρ/8 := by
  have hs := scale_pos hm
  have hb : (m:ℝ)^10 ≤ 2^10 * scale m ^ 10 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [scale_half m]) _
  have ht := tolerance_pos
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 336*(m:ℝ)^10)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 336)) (by positivity : 0 ≤ tolerance * (ρ * scale m ^ (-(10:ℝ))))) ?_
  rw [Real.rpow_neg hs.le,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,tolerance]
  apply le_of_eq
  field_simp
  ring

theorem grid_small (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) :
    ∀ᶠ i in atTop, ∀ n h J, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      J ≤ stride (M i) (K i) a →
      336*(M i:ℝ)^10*gridCost (M i) J n ≤ marginGain (M i) n h / 8 := by
  have hg := ((growth_grid hr ha ha').polynomial hr.blocks 10).const_mul hr.blocks
    (by norm_num : (0:ℝ) ≤ 336)
  filter_upwards [floor_loss hr.blocks hg (sub_lt_sub_right hx 1)
    (by norm_num : (0:ℝ) < 1/8)] with i hi n h J hn hh hj
  have he := hi _ _ hn hh
  rw [← mul_assoc,one_div,inv_mul_eq_div] at he
  exact le_trans (mul_le_mul_of_nonneg_left
    ((smaller_grid hj _ _).trans (grid_mono _ _ hn)) (by positivity)) he

theorem delta_small (hr : Regime M K x) (ht : 0 < θ) :
    ∀ᶠ i in atTop, ∀ n h, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      margin (M i) (eps (M i)) ≤ marginGain (M i) n h / 8 := by
  filter_upwards [floor_loss hr.blocks (growth_margin hr.blocks) (θ := θ)
    (by linarith) (by norm_num : (0:ℝ) < 1/8)] with i hi n h hn hh
  simpa only [one_div,inv_mul_eq_div] using hi _ _ hn hh

theorem full_cost_small (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) :
    ∀ᶠ i in atTop, ∀ n h J t E,
      InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) → J ≤ stride (M i) (K i) a →
      E ≤ tolerance * (marginGain (M i) n h * scale (M i)^(-(10:ℝ))) →
      margin (M i) (eps (M i)) + 336*(M i:ℝ)^10*
        fullCost n J (K i) (full (M i) (K i) \ t) E ≤ marginGain (M i) n h / 2 := by
  have ht := (div_nonneg hr.nonneg ha.le).trans_lt hx
  filter_upwards [hr.large,hr.orders,hr.blocks.eventually_ge_atTop 32768,
    grid_small hr ha ha' hx,delta_small hr ht] with i hi hk hm hg hd n h J t E hn hh hJ he
  have h0 : 0 < M i := by omega
  have hs := scale_pos h0
  have hp : 0 ≤ marginGain (M i) n h := by unfold marginGain; positivity
  have h₁ := error_small h0 hp he
  have h₂ := hg _ _ _ hn hh hJ
  have h₃ := hd _ _ hn hh
  have h₄ := mul_le_mul_of_nonneg_left (full_bound (full_roster hi.room hk.1 hk.2) hm n J t E)
    (by positivity : 0 ≤ 336*(M i:ℝ)^10)
  linarith only [h₁,h₂,h₃,h₄,hp]

theorem eventually_tolerated (hm : Tendsto M atTop atTop)
    (he : e =o[atTop] (fun i => marginGain (M i) (N i) (H i) * scale (M i)^(-(10:ℝ)))) :
    ∀ᶠ i in atTop, e i ≤ tolerance *
      (marginGain (M i) (N i) (H i) * scale (M i)^(-(10:ℝ))) := by
  filter_upwards [he.bound tolerance_pos,hm.eventually_gt_atTop 0] with i hi hp
  have hs := scale_pos hp
  have hh : 0 ≤ marginGain (M i) (N i) (H i) := by unfold marginGain; positivity
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (by positivity :
    0 ≤ marginGain (M i) (N i) (H i) * scale (M i)^(-(10:ℝ)))] at hi
  exact (le_abs_self _).trans hi

end
end Arithmetic.ContinuousTime
