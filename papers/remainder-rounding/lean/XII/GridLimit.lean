import XII.GridLog

/-! The least length has additive log error tending to zero. The order enters A (9). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r : ℕ}

theorem Family.spacing_ratio (h : Family P Q) :
    Tendsto (fun r => (spacing P Q r:ℝ) / floorLength Q r) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => (r:ℝ)^2 * (1/4:ℝ)) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht)
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [h.spacing_small (by norm_num : (0:ℝ) < 1/4)] with r hr
  have hm := spacing_pos P Q r
  have hf := floor_pos Q r
  dsimp only [Function.comp_apply]
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
    Real.log_div (by positivity) (by positivity),floor_log]
  linarith only [hr,mul_le_mul_of_nonneg_left h.base_log (sq_nonneg (r:ℝ))]

theorem grid_lower (P Q r : ℕ) :
    (r:ℝ)^2 * Real.log Q.minFac ≤ Real.log (sites P Q r) := by
  rw [← floor_log]
  exact Real.log_le_log (by exact_mod_cast floor_pos _ _) (by exact_mod_cast (grid_spec P Q r).1)

theorem Family.log_error (h : Family P Q) :
    Tendsto (fun r => Real.log (sites P Q r) - (r:ℝ)^2 * Real.log Q.minFac) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.spacing_ratio
    (fun r => sub_nonneg.mpr (grid_lower _ _ _)) ?_
  intro r
  have hm := sites_pos P Q r
  have hf := floor_pos Q r
  have he : (sites P Q r:ℝ) ≤ floorLength Q r + (spacing P Q r:ℝ) := by
    exact_mod_cast (grid_spec P Q r).2.1.le
  dsimp only
  rw [← floor_log,← Real.log_div (by positivity) (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),
    one_mul,add_comm]
  exact he

theorem Family.quadratic (h : Family P Q) (r : ℕ) :
    (r:ℝ)^2 / 2 ≤ Real.log (sites P Q r) := by
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h.base_log (sq_nonneg (r:ℝ))])
    (grid_lower _ _ _)

theorem Family.sites_top (h : Family P Q) : Tendsto (sites P Q) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro r
  have he : r ≤ r^2 := Nat.le_self_pow (by decide) _
  exact le_trans (Nat.lt_two_pow_self (n:=r)).le ((Nat.pow_le_pow_right (by decide : 0 < 2)
    he).trans ((Nat.pow_le_pow_left h.right_prime.two_le _).trans (grid_spec P Q r).1))

theorem Family.demand_top (h : Family P Q) : Tendsto (demand Q) atTop atTop :=
  tendsto_atTop_mono (fun r => (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) r).trans (h.k_lower r)) tendsto_id

theorem Family.height_small (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, 2 * Real.log (sites P Q r) ≤ (r:ℝ)^3 := by
  filter_upwards [h.log_error.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * Real.log Q.minFac+2)),
    eventually_ge_atTop 1] with r hr ht hh
  have he : (1:ℝ) ≤ r := by exact_mod_cast hh
  linarith only [hr,one_le_pow₀ (n:=2) he,mul_le_mul_of_nonneg_right ht (sq_nonneg (r:ℝ))]

theorem Family.ratio_upper (h : Family P Q) (hr : 0 < r) :
    ratioK (sites P Q r) (demand Q r) ≤ 3 * Q.totient * (r:ℝ) := by
  have hp := h.quadratic r
  have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [ratioK,div_le_iff₀ (lt_of_lt_of_le (by positivity) hp),h.k_eq]
  have hu := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 3 * Q.totient * (r:ℝ))
  linarith only [hu,mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ (Q.totient:ℝ)*(r:ℝ)^2)]

theorem Family.eventually_request (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, InWindow 1 (sites P Q r) (demand Q r) := by
  filter_upwards [h.height_small,eventually_gt_atTop 0,
    eventually_log_small (9*(Q.totient:ℝ)) (by norm_num : (0:ℝ) < 1/2) 1,
    logN_top.comp h.sites_top |>.eventually (eventually_ge_atTop 1)] with r hr hp ht hh
  change 1 ≤ Real.log (sites P Q r) at hh
  have hpos : 0 < Real.log (sites P Q r) := by linarith
  have he := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Nat.cast_ofNat] at he
  rw [pow_one] at ht
  have hx := mul_le_mul (h.ratio_upper hp) he (Real.log_nonneg (by linarith)) (by positivity)
  have hh' : ratioK (sites P Q r) (demand Q r) * Real.log (2*Real.log (sites P Q r))
      ≤ Real.log (sites P Q r) :=
    hx.trans (le_trans (by linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) r)]) (h.quadratic r))
  rw [ratioK,div_mul_eq_mul_div,div_le_iff₀ hpos] at hh'
  rwa [InWindow,one_mul,sq]

end
end XII
