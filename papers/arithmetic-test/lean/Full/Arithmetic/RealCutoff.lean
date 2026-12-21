import Arithmetic.PrimeCurve
import Mathlib.Topology.Order.IntermediateValue

/-! The largest real solution of (x−1)/log x ≤ y, for large y. -/
namespace Arithmetic.PrimeWeight
open Filter
open scoped Topology Classical
noncomputable section

def growth (y : ℝ) := y * Real.log y
def level (x : ℝ) := (x-1)/Real.log x
def boundary (y : ℝ) :=
  if h : ∃ x, 1 < x ∧ level x = y then Classical.choose h else 2

variable {x y c : ℝ}

theorem growth_atTop : Tendsto growth atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop

theorem level_strict : StrictMonoOn level (Set.Ioi 1) := by
  intro u hu v hv huv
  change 1 < u at hu
  change 1 < v at hv
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans huv
  have he := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  rw [Real.log_div hv0.ne' hu0.ne',le_sub_iff_add_le,le_div_iff₀ hu0] at he
  have hf := Real.log_lt_sub_one_of_pos (inv_pos.mpr hu0)
    (inv_lt_one_of_one_lt₀ hu).ne
  rw [Real.log_inv,← one_div,lt_sub_iff_add_lt,lt_div_iff₀ hu0] at hf
  rw [level,level,div_lt_div_iff₀ (Real.log_pos hu) (Real.log_pos hv)]
  apply lt_of_mul_lt_mul_left _ hu0.le
  linarith only [mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ u-1),
    mul_lt_mul_of_pos_right hf (by linarith : 0 < v-u)]

theorem log_growth (hc : 0 < c) :
    Tendsto (fun y => Real.log (c * growth y) / Real.log y) atTop (𝓝 1) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at h
  have hh := ((Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const 1).add
    (h.comp Real.tendsto_log_atTop)
  rw [zero_add,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  have hy0 : 0 < y := by linarith
  have hl := Real.log_pos hy
  simp only [Function.comp_apply,growth,Real.log_mul hc.ne' (mul_pos hy0 hl).ne',
    Real.log_mul hy0.ne' hl.ne',add_div,div_self hl.ne',add_assoc]

theorem level_scale (hc : 0 < c) :
    Tendsto (fun y => level (c * growth y) / y) atTop (𝓝 c) := by
  have hh := ((growth_atTop.const_div_atTop 1).const_sub c).div (log_growth hc) one_ne_zero
  rw [sub_zero,div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (growth_atTop.const_mul_atTop hc).eventually_gt_atTop 1] with y hy he
  have hy0 : 0 < y := by linarith
  have hl := Real.log_pos hy
  have hv := Real.log_pos he
  simp only [Pi.div_apply,level,growth] at *
  field_simp
  ring

theorem lower_scale (hc : 0 < c) (h : c < 1) :
    ∀ᶠ y in atTop, 1 < c*growth y ∧ level (c*growth y) < y := by
  filter_upwards [(growth_atTop.const_mul_atTop hc).eventually_gt_atTop 1,
    (level_scale hc).eventually_lt_const h,eventually_gt_atTop (0:ℝ)] with y he h' hy
  exact ⟨he,(div_lt_one hy).mp h'⟩

theorem upper_scale (hc : 1 < c) :
    ∀ᶠ y in atTop, 2 < c*growth y ∧ y < level (c*growth y) := by
  have h0 := zero_lt_one.trans hc
  filter_upwards [(growth_atTop.const_mul_atTop h0).eventually_gt_atTop 2,
    (level_scale h0).eventually_const_lt hc,eventually_gt_atTop (0:ℝ)] with y he h' hy
  exact ⟨he,(one_lt_div hy).mp h'⟩

theorem boundary_eq : ∀ᶠ y in atTop, 1 < boundary y ∧ level (boundary y) = y := by
  filter_upwards [upper_scale (by norm_num : (1:ℝ) < 2),eventually_ge_atTop (level 2)]
    with y he hy
  have h : ContinuousOn level (Set.Icc 2 (2*growth y)) :=
    (continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.log (fun x hx => by have := hx.1; simp only [id]; linarith))
      (fun x hx => (Real.log_pos (by linarith [hx.1])).ne')
  obtain ⟨x,hx,hg⟩ := intermediate_value_Icc he.1.le h (show y ∈ _ from ⟨hy,he.2.le⟩)
  have ex : ∃ x, 1 < x ∧ level x = y := ⟨x,by linarith [hx.1],hg⟩
  rw [boundary,dif_pos ex]
  exact Classical.choose_spec ex

theorem greatest : ∀ᶠ y in atTop,
    IsGreatest {x : ℝ | 1 < x ∧ level x ≤ y} (boundary y) := by
  filter_upwards [boundary_eq] with y hy
  exact ⟨⟨hy.1,hy.2.le⟩,fun _ hx => (level_strict.le_iff_le hx.1 hy.1).mp
    (hx.2.trans_eq hy.2.symm)⟩

theorem boundary_limit : Tendsto (fun y => boundary y / growth y) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨c,hc,h⟩ := exists_between (max_lt hl (show (0:ℝ) < 1 from zero_lt_one))
    obtain ⟨hlc,hc0⟩ := max_lt_iff.mp hc
    filter_upwards [lower_scale hc0 h,greatest,growth_atTop.eventually_gt_atTop 0]
      with y he hg hy
    exact hlc.trans_le ((le_div_iff₀ hy).mpr (hg.2 ⟨he.1,he.2.le⟩))
  · intro c hc
    filter_upwards [upper_scale hc,boundary_eq,growth_atTop.eventually_gt_atTop 0]
      with y he hb hy
    exact (div_lt_iff₀ hy).mpr ((level_strict.lt_iff_lt hb.1 (by
      change 1 < c*growth y; linarith [he.1])).mp (hb.2.trans_lt he.2))

end
end Arithmetic.PrimeWeight
