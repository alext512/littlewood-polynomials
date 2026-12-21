import Arithmetic.Large

/-! The sum of log weights for all small prime bases, with the largest
exponent allowed at each base, is negligible on the block scale. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

def baseCost (m : ℕ) := (smallEnd m:ℝ) * Real.log (↑(m^5:ℕ) : ℝ)

theorem log_scale_bound {m : ℕ} (hm : 4 ≤ m) : Real.log m ≤ 2 * Real.log (scale m) := by
  have hh : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hs : (m:ℝ) ≤ (scale m)^2 := by nlinarith [scale_half m]
  have hp := scale_pos (by omega : 0 < m)
  have he := Real.log_le_log (by linarith : 0 < (m:ℝ)) hs
  rw [Real.log_pow] at he
  simpa only [Nat.cast_ofNat] using he

theorem logm_scale_zero : Tendsto (fun m : ℕ => Real.log m / scale m) atTop (𝓝 0) := by
  have hh := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
    scale_atTop).const_mul 2
  simp only [Function.comp_def,Real.rpow_one,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_nonneg (Real.log_natCast_nonneg _) (scale_pos hm).le
  · filter_upwards [eventually_ge_atTop 4] with m hm
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (log_scale_bound hm) (scale_pos (by omega)).le

theorem baseCost_nonneg (m : ℕ) : 0 ≤ baseCost m :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem baseCost_zero : Tendsto (fun m => baseCost m / scale m) atTop (𝓝 0) := by
  have hh := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).tendsto_div_nhds_zero.comp
    scale_atTop).const_mul 20
  simp only [Function.comp_def,mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm
    exact div_nonneg (baseCost_nonneg _) (scale_pos hm).le
  · filter_upwards [eventually_ge_atTop 4,cutoff_atTop.eventually_ge_atTop 1] with m hm hc
    have hs := scale_pos (by omega : 0 < m)
    have h1 : (smallEnd m:ℝ) ≤ 2*cutoff m := by
      rw [smallEnd,Nat.cast_succ]
      linarith [Nat.floor_le (show 0 ≤ cutoff m by linarith)]
    have h2 : Real.log (↑(m^5:ℕ) : ℝ) ≤ 10 * Real.log (scale m) := by
      rw [Nat.cast_pow,Real.log_pow]
      push_cast
      linarith [log_scale_bound hm]
    have h3 := mul_le_mul h1 h2 (Real.log_natCast_nonneg _) (by linarith)
    refine (div_le_div_of_nonneg_right h3 hs.le).trans_eq ?_
    have he : cutoff m * (scale m)^((1:ℝ)/3) = scale m := by
      rw [cutoff,← Real.rpow_add hs,show (2:ℝ)/3+1/3 = 1 by norm_num,Real.rpow_one]
    rw [← mul_div_assoc,div_eq_div_iff hs.ne' (Real.rpow_pos_of_pos hs _).ne']
    linear_combination 20 * (Real.log (scale m)) * he

theorem mass_small_cost {m : ℕ} {s : Finset ℕ} (hm : 0 < m)
    (hs : ∀ d ∈ s, d ≤ m^5) :
    mass (s.filter fun d => d.minFac < smallEnd m) ≤ baseCost m :=
  mass_small_le (pow_pos hm _) hs _

end
end Arithmetic
