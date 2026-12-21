import Arithmetic.Rates

/-! The inward shift at the individual length, with error uniform in the list. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {m n : ℕ} {a : ℝ}

theorem log_in_block (h : InBlock m n) :
    scale m ≤ Real.log n ∧ Real.log n < scale m + Real.log 2 := by
  have hp : (0:ℝ) < block m := by exact_mod_cast block_pos m
  refine ⟨Real.log_le_log hp (by exact_mod_cast h.1),?_⟩
  rw [scale,← Real.log_mul hp.ne' (by norm_num),mul_comm]
  exact Real.log_lt_log (by exact_mod_cast h.pos) (by exact_mod_cast h.2)

theorem log_margin_error (hm : 2 ≤ m) (h : InBlock m n) (ha : Allowed m a) :
    0 ≤ Real.log (margin m a) - (-1+a+eps m)*Real.log n ∧
    Real.log (margin m a) - (-1+a+eps m)*Real.log n < 2 * Real.log 2 := by
  have h₀ : (0:ℝ) < block m := by exact_mod_cast block_pos m
  have h₁ := Real.log_le_log (delta_pos m a) (delta_le_margin m a)
  have h₂ := Real.log_lt_log (margin_pos m a) (margin_lt m a)
  rw [Real.log_mul (by norm_num) (delta_pos m a).ne'] at h₂
  rw [delta,Real.log_rpow h₀] at h₁ h₂
  change _ * scale m ≤ _ at h₁
  change _ < _ + _ * scale m at h₂
  obtain ⟨h₃,h₄⟩ := log_in_block h
  have h₅ : 0 ≤ 1 - a - eps m := by linarith [eps_le hm, ha.2]
  have h₆ : 0 ≤ a + eps m := by linarith [eps_pos hm, ha.1]
  constructor
  · linarith [mul_nonneg h₅ (sub_nonneg.mpr h₃)]
  · linarith [mul_nonneg h₆ (sub_nonneg.mpr h₃)]

theorem log_margin_ratio (hm : 2 ≤ m) (h : InBlock m n) (ha : Allowed m a) :
    -1+a+eps m ≤ Real.log (margin m a) / Real.log n ∧
    Real.log (margin m a) / Real.log n ≤ -1+a+eps m + 2 * Real.log 2 / scale m := by
  have hp := scale_pos (show 0 < m by omega)
  have hl := (log_in_block h).1
  have hn := hp.trans_le hl
  obtain ⟨hlow,hupp⟩ := log_margin_error hm h ha
  refine ⟨(le_div_iff₀ hn).mpr (by linarith),?_⟩
  apply le_trans _ (add_le_add_left
    (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.log 2) hp hl) _)
  rw [← sub_le_iff_le_add',div_sub' hn.ne',mul_comm (Real.log n)]
  exact div_le_div_of_nonneg_right hupp.le hn.le

theorem inward_exponent :
    Tendsto (fun n => Real.log (margin (ell n) (eps (ell n))) / Real.log n) atTop (𝓝 (-1)) := by
  have h := eps_zero.comp ell_atTop
  have h' := (h.const_add (-1)).add h
  simp only [Function.comp_apply,add_zero] at h'
  have hu := h'.add ((scale_atTop.comp ell_atTop).const_div_atTop (2 * Real.log 2))
  simp only [Function.comp_apply,add_zero] at hu
  have h₀ := (ell_atTop.eventually_ge_atTop 2).and (eventually_gt_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h' hu
    (h₀.mono fun _ ⟨hm,hn⟩ => (log_margin_ratio hm (block_log hn) (allowed_eps hm)).1)
    (h₀.mono fun _ ⟨hm,hn⟩ => (log_margin_ratio hm (block_log hn) (allowed_eps hm)).2)

theorem uniform_radius (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, InBlock m n → ∀ a : ℝ, Allowed m a →
      (n:ℝ)^(-1+a+eps m) ≤ margin m a ∧ margin m a ≤ (n:ℝ)^(-1+a+η) := by
  have he := eps_zero.add (scale_atTop.const_div_atTop (2 * Real.log 2))
  rw [zero_add] at he
  filter_upwards [eventually_ge_atTop 2, he.eventually_lt_const hη] with m hm h
  intro n hn a ha
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn.pos
  have hp := (scale_pos (show 0 < m by omega)).trans_le (log_in_block hn).1
  obtain ⟨hl,hu⟩ := log_margin_ratio hm hn ha
  rw [← Real.log_le_log_iff (by positivity) (margin_pos m a),
    ← Real.log_le_log_iff (margin_pos m a) (by positivity),Real.log_rpow h₀,Real.log_rpow h₀]
  exact ⟨(le_div_iff₀ hp).mp hl, (div_le_iff₀ hp).mp (by linarith)⟩

theorem inward_radius (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(-1:ℝ) ≤ margin (ell n) (eps (ell n)) ∧
      margin (ell n) (eps (ell n)) ≤ (n:ℝ)^(-1+η) := by
  filter_upwards [ell_atTop.eventually (uniform_radius (η/2) (by linarith)),
    ell_atTop.eventually_ge_atTop 2, eventually_gt_atTop 0,
    (eps_zero.comp ell_atTop).eventually_lt_const (show 0 < η/2 by linarith)] with n hu hm hn he
  obtain ⟨hl,hh⟩ := hu n (block_log hn) _ (allowed_eps hm)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change eps (ell n) < η/2 at he
  exact ⟨(Real.rpow_le_rpow_of_exponent_le hn' (by linarith [eps_pos hm])).trans hl,
    hh.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith))⟩

end
end Arithmetic
