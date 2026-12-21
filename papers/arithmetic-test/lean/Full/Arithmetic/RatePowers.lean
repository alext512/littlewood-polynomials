import Arithmetic.ContinuousRates

/-! The estimates at (51) for arbitrary additional fixed real powers
of M. Uniformity in the new length and the displacement precedes
specialization to a sequence. -/
namespace Arithmetic.ContinuousTime
open Filter Asymptotics
open scoped Topology
noncomputable section

variable {a x b w θ η : ℝ} {M K N H : ℕ → ℕ} {f : ℕ → ℝ}

theorem floor_loss (hm : Tendsto M atTop atTop) (hf : Growth M f b)
    (hb : b < θ-1) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ n h, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      f i ≤ η * marginGain (M i) n h := by
  have he := below_floor hm (hf.const_mul hm (inv_pos.mpr hη).le) hb
  filter_upwards [he,hm.eventually_gt_atTop 0] with i hi hp n h hn hh
  exact (inv_mul_le_iff₀ hη).mp (hi.trans (floor_le hp hn hh))

theorem power_small (hm : Tendsto M atTop atTop) (hf : Growth M f b)
    (hb : b < θ-1) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ n h, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      scale (M i)^C * f i ≤ η * marginGain (M i) n h := by
  filter_upwards [floor_loss hm (hf.polynomial hm ⌈C⌉₊) hb hη,hf.nonneg,
    (scale_atTop.comp hm).eventually_ge_atTop 1] with i he hp hs n h hn hh
  refine le_trans ?_ (he n h hn hh)
  apply mul_le_mul_of_nonneg_right _ hp
  have hc := Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil C)
  rw [Real.rpow_natCast] at hc
  exact hc.trans (pow_le_pow_left₀ (zero_le_one.trans hs) (scale_le _) _)

theorem power_little_o (hm : Tendsto M atTop atTop) (hf : Growth M f b)
    (hb : b < θ-1) (C : ℝ) (hn : ∀ᶠ i in atTop, InBlock (M i) (N i))
    (hh : ∀ᶠ i in atTop, sizeAt (M i) θ ≤ H i) :
    (fun i => scale (M i)^C * f i) =o[atTop] (fun i => marginGain (M i) (N i) (H i)) := by
  refine IsLittleO.of_bound fun η hη => ?_
  filter_upwards [power_small hm hf hb C hη,hf.nonneg,hm.eventually_gt_atTop 0,hn,hh]
    with i hi hp he hN hH
  have hs := scale_pos he
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ scale (M i)^C * f i),Real.norm_eq_abs]
  exact (hi _ _ hN hH).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hη.le)

theorem fifty_one_uniform (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (C : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, ∀ n h, InBlock (M i) n → sizeAt (M i) θ ≤ (h:ℕ) →
      (stride (M i) (K i) a:ℝ) * scale (M i)^C / n ≤ η * marginGain (M i) n h ∧
      scale (M i)^C * margin (M i) (eps (M i)) ≤ η * marginGain (M i) n h := by
  have ht := (div_nonneg hr.nonneg ha.le).trans_lt hx
  have hg := power_small hr.blocks (divided (hr.stride_growth ha ha')) (sub_lt_sub_right hx 1) C hη
  have hd := power_small hr.blocks (growth_margin hr.blocks) (θ := θ) (by linarith) C hη
  filter_upwards [hg,hd,hr.blocks.eventually_gt_atTop 0] with i hi hi' hp n h hn hh
  refine ⟨le_trans ?_ (hi _ _ hn hh),hi' _ _ hn hh⟩
  have hs := scale_pos hp
  rw [← mul_div_assoc,mul_comm (scale (M i)^C)]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast block_pos _)
    (by exact_mod_cast hn.1)

theorem fifty_one (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (hn : ∀ᶠ i in atTop, InBlock (M i) (N i))
    (hh : ∀ᶠ i in atTop, sizeAt (M i) θ ≤ H i) (C : ℝ) :
    (fun i => (stride (M i) (K i) a:ℝ) * scale (M i)^C / N i) =o[atTop]
      (fun i => marginGain (M i) (N i) (H i)) ∧
    (fun i => scale (M i)^C * margin (M i) (eps (M i))) =o[atTop]
      (fun i => marginGain (M i) (N i) (H i)) := by
  have ht := (div_nonneg hr.nonneg ha.le).trans_lt hx
  refine ⟨IsLittleO.of_bound fun η hη => ?_,
    power_little_o hr.blocks (growth_margin hr.blocks) (θ := θ) (by linarith) C hn hh⟩
  filter_upwards [fifty_one_uniform hr ha ha' hx C hη,hr.blocks.eventually_gt_atTop 0,hn,hh]
    with i hi hp hN hH
  have hs := scale_pos hp
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (stride (M i) (K i) a:ℝ) * scale (M i)^C / N i),
    Real.norm_eq_abs]
  exact (hi _ _ hN hH).1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hη.le)

theorem smooth_little_o (hm : Tendsto M atTop atTop) (hw : 2*w-1 < θ)
    (hn : ∀ᶠ i in atTop, InBlock (M i) (N i))
    (hh : ∀ᶠ i in atTop, sizeAt (M i) θ ≤ H i) (C : ℝ) :
    (fun i => scale (M i)^C * sizeAt (M i) (w-1)^2) =o[atTop]
      (fun i => marginGain (M i) (N i) (H i)) := by
  have hg := growth_size M (w-1)
  simp only [sq]
  exact power_little_o hm (hg.mul hg) (by linarith) C hn hh

end
end Arithmetic.ContinuousTime
