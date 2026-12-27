import XII.GridLimit
import XII.Reserve

/-! The exponential numerator beats every polynomial, and the margin itself tends to zero. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q r n k e : ℕ} {a A B γ : ℝ}

theorem eventual_linear (a : ℝ) (hb : 0 < B) :
    ∀ᶠ r : ℕ in atTop, a ≤ B*r :=
  ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hb).eventually (eventually_ge_atTop a)

theorem eventual_exp (hg : 0 < γ) (a : ℝ) (e : ℕ) :
    ∀ᶠ r : ℕ in atTop, a*(r:ℝ)^e ≤ Real.exp (γ*r) := by
  by_cases ha : 0 < a
  · filter_upwards [eventually_gt_atTop 0,eventual_linear (Real.log a) (half_pos hg),
      eventually_log_small (e:ℝ) (half_pos hg) 1] with r hr hs ht
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_mul ha.ne'
      (by positivity),Real.log_pow,Real.log_exp]
    rw [pow_one] at ht
    linarith
  exact Eventually.of_forall fun _ => (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha)
    (by positivity)).trans (Real.exp_pos _).le

theorem Family.scale_bound (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, 2 * demand Q r + Real.log (sites P Q r) + 1 ≤ (r:ℝ)^5 := by
  filter_upwards [h.height_small,eventually_ge_atTop (3*Q.totient)] with r hh hr
  have hp := h.phi_two
  have ht : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
  have he : 2 * (demand Q r:ℝ) ≤ (r:ℝ)^4 := by exact_mod_cast h.k_upper hr
  have hu : (1:ℝ) ≤ r := by linarith
  linarith only [he,hh,pow_le_pow_right₀ hu (by decide : 3 ≤ 4),one_le_pow₀ (n:=4) hu,
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (r:ℝ)^4)]

def scaleSize (n k : ℕ) := 2*(k:ℝ) + Real.log n + 1

theorem scale_one (n k : ℕ) : 1 ≤ scaleSize n k := by
  unfold scaleSize
  linarith [Real.log_natCast_nonneg n,Nat.cast_nonneg (α:=ℝ) k]

theorem scale_k (n k : ℕ) : 2*(k:ℝ) ≤ scaleSize n k := by
  unfold scaleSize
  linarith [Real.log_natCast_nonneg n]

theorem scale_h (n k : ℕ) : Real.log n ≤ scaleSize n k := by
  unfold scaleSize
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem Family.dominates (h : Family P Q) (hg : 0 < γ) (a : ℝ) (e : ℕ) :
    ∀ᶠ r : ℕ in atTop, a * scaleSize (sites P Q r) (demand Q r)^e ≤ Real.exp (γ*r) := by
  filter_upwards [h.scale_bound,eventual_exp hg |a| (5*e)] with r hs he
  rw [pow_mul] at he
  have hx := scale_one (sites P Q r) (demand Q r)
  apply le_trans _ he
  exact mul_le_mul (le_abs_self a) (pow_le_pow_left₀ (zero_le_one.trans hx) hs e)
    (pow_nonneg (zero_le_one.trans hx) _) (abs_nonneg _)

theorem Family.beats (h : Family P Q) (hg : 0 < γ) (a : ℝ) (e : ℕ) :
    ∀ᶠ r : ℕ in atTop, a * scaleSize (sites P Q r) (demand Q r)^e / sites P Q r <
      tolerance (sites P Q r) r γ := by
  filter_upwards [h.dominates hg (a+1) e] with r he
  apply div_lt_div_of_pos_right _ (by exact_mod_cast sites_pos P Q r)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one a)
    (pow_pos (zero_lt_one.trans_le (scale_one _ _)) _)) he

theorem Family.tiny (h : Family P Q) (γ : ℝ) :
    Tendsto (fun r => tolerance (sites P Q r) r γ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  · exact Eventually.of_forall fun r => by unfold tolerance; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(γ+1)))]
    with r hr
  have hn := sites_pos P Q r
  dsimp only [tolerance,Function.comp_apply] at *
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_div
    (by positivity) (by positivity),Real.log_exp,Real.log_exp]
  linarith only [h.quadratic r,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r)]

theorem Family.mild (h : Family P Q) (ha : Cheb A) :
    ∀ᶠ r : ℕ in atTop, Mild (sites P Q r) (demand Q r) A ∧
      Guards (sites P Q r) (demand Q r) := by
  filter_upwards [h.eventually_request,h.sites_top.eventually (uniform_window zero_lt_one ha),
    eventually_gt_atTop 0] with r hw he hr
  have hk := (pow_pos hr 3).trans_le (h.k_lower r)
  obtain ⟨hm,_,hg⟩ := he (demand Q r) hk hw
  exact ⟨hm,hg (grid_even _ hk)⟩

theorem Family.enough (h : Family P Q) (hg : 0 < γ) :
    ∀ᶠ r : ℕ in atTop,
      slack (sites P Q r) (demand Q r) ≤ tolerance (sites P Q r) r γ := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,h.dominates hg 1 (allowancePower A+3)] with r hm hd
  rw [one_mul,pow_add] at hd
  refine hm.1.margin_bound.trans (div_le_div_of_nonneg_right (le_trans ?_ hd) (by positivity))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (scale_k _ _) _)
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) (scale_h _ _) _) (by positivity)
    (pow_nonneg (zero_le_one.trans (scale_one _ _)) _)

end
end XII
