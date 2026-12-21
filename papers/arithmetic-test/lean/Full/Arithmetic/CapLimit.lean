import Arithmetic.CompulsoryWeight

/-! The exact logarithmic ratio at the cap in §4. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

theorem ell_log_limit :
    Tendsto (fun m : ℕ => Real.log m / (ell m:ℝ)) atTop (𝓝 (Real.log 2)) := by
  have hh := ((tendsto_natCast_atTop_atTop.comp ell_atTop).const_div_atTop (Real.log 2)).const_add
    (Real.log 2)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    rw [le_div_iff₀ (by exact_mod_cast ell_pos hm),mul_comm]
    exact ell_upper (by omega)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have h : (m:ℝ) < 2^(ell m+1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have he := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) h.le
    rw [Real.log_pow,Nat.cast_succ] at he
    have hp : (0:ℝ) < ell m := by exact_mod_cast ell_pos hm
    rw [Function.comp_apply,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

theorem scale_ell_limit :
    Tendsto (fun m => Real.log (scale m) / (ell m:ℝ)) atTop (𝓝 (Real.log 2)) := by
  have he := ell_log_limit.add
    ((tendsto_natCast_atTop_atTop.comp ell_atTop).const_div_atTop (Real.log (Real.log 2)))
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [scale_eq,Real.log_mul (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',add_div]
  rfl

theorem cap_round_limit :
    Tendsto (fun m => (cap m:ℝ)*ell m/(m:ℝ)^2) atTop (𝓝 2) := by
  have he := (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ)).const_add 2
  rw [add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hm' : 0 < m := by omega
    exact (le_div_iff₀ (by positivity)).mpr (cap_lower hm)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hp : (0:ℝ) < ell m := by exact_mod_cast ell_pos hm
    have hx : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(m:ℝ)^2/ell m)
    have hs := mul_le_mul_of_nonneg_right hh.le hp.le
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hs
    have hl : (ell m:ℝ) ≤ m := by exact_mod_cast Nat.log_le_self 2 m
    rw [div_le_iff₀ (by positivity),add_mul,show (1:ℝ)/m*m^2 = m by field_simp; ring]
    exact hs.trans (add_le_add le_rfl hl)

theorem cap_intensity :
    Tendsto (fun m => intensity m (cap m)) atTop (𝓝 (2/Real.log 2)) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := (cap_round_limit.mul scale_ell_limit).div_const ((Real.log 2)^2)
  rw [show 2*Real.log 2/(Real.log 2)^2 = 2/Real.log 2 by field_simp; ring] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hp : (0:ℝ) < ell m := by exact_mod_cast ell_pos hm
  have hx : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [intensity,scale_eq]
  field_simp
  ring

theorem cap_regime : Regime id cap (2/Real.log 2) := by
  refine ⟨tendsto_id,?_,cap_intensity⟩
  filter_upwards [eventually_ge_atTop 2] with m hm
  have h := ell_pos hm
  have hm' : 0 < m := by omega
  exact ⟨Nat.ceil_pos.mpr (by positivity),le_rfl⟩

theorem cap_mandatory_limit :
    Tendsto (fun m => Real.log (mandatory m (cap m))/scale m) atTop (𝓝 (2/Real.log 2)) :=
  cap_regime.mandatory_limit

end
end Arithmetic
