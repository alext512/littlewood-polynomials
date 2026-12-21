import Arithmetic.Sizes

/-! Scale comparisons. In particular k / (ε log X)^2 tends uniformly to zero
even at the ceiling in the order cap. -/
namespace Arithmetic
open Filter
noncomputable section

variable {m k : ℕ} {a : ℝ}

theorem width_le_scale (hm : 2 ≤ m) : width m ≤ scale m :=
  mul_le_of_le_one_left (scale_pos (by omega)).le ((eps_le hm).trans (by norm_num))

theorem log_pow_width (d : ℕ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, Real.log m ^ d ≤ a * width m := by
  have he := (isLittleO_log_rpow_rpow_atTop (d:ℝ)
    (show (0:ℝ) < 1 / 2 by norm_num)).def (by positivity : 0 < a/64)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,eventually_ge_atTop 2] with m h hm
  simp only [Real.rpow_natCast, Real.norm_eq_abs,← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  exact ((le_abs_self _).trans h).trans (by linarith [mul_le_mul_of_nonneg_left (width_sqrt hm) ha.le])

theorem height_sq (hm : 2 ≤ m) : (height m:ℝ)^2 ≤ 4 * Real.sqrt (ell m) := by
  refine (pow_le_pow_left₀ (by positivity) (height_upper hm) 2).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
  norm_num

theorem width_mul_height (hm : 2 ≤ m) :
    width m * (height m:ℝ) = scale m / 16 := by
  have := height_pos hm
  rw [width,eps]
  field_simp
  ring

theorem cap_times_ell (hm : 2 ≤ m) :
    (cap m : ℝ) * (ell m:ℝ) ≤ 3 * (m:ℝ)^2 := by
  have he : 0 < (ell m:ℝ) := by exact_mod_cast ell_pos hm
  have h := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2*(m:ℝ)^2 / (ell m:ℝ))).le
  have h' := mul_le_mul_of_nonneg_right h he.le
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at h'
  have hl : (ell m:ℝ) ≤ m := by exact_mod_cast Nat.log_le_self _ _
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold cap
  nlinarith

theorem width_sq (hm : 2 ≤ m) :
    (m:ℝ)^2 ≤ 4096 * (width m)^2 * Real.sqrt (ell m) := by
  have he := mul_le_mul_of_nonneg_left (height_sq hm) (sq_nonneg (width m))
  have hs : (m:ℝ)/2 ≤ width m * height m * 16 := by
    rw [width_mul_height hm,div_mul_cancel₀ _ (by norm_num : (16:ℝ) ≠ 0)]
    exact scale_half m
  have hh := pow_le_pow_left₀ (by positivity) hs 2
  nlinarith

theorem cap_width (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, a * cap m ≤ width m ^ 2 := by
  filter_upwards [ell_atTop.eventually (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((12288*a)^2))),eventually_ge_atTop 2] with m h hm
  have hs : 12288*a ≤ Real.sqrt (ell m) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)
  have he : 0 < (ell m:ℝ) := by exact_mod_cast ell_pos hm
  apply le_of_mul_le_mul_right _ he
  calc _
      ≤ a * (3 * (m:ℝ)^2) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (cap_times_ell hm) ha.le
    _ ≤ a * (3 * (4096 * width m ^ 2 * Real.sqrt (ell m))) := by gcongr a * (3 * ?_); exact width_sq hm
    _ = 12288 * a * (width m ^ 2 * Real.sqrt (ell m)) := by ring
    _ ≤ Real.sqrt (ell m) * (width m ^ 2 * Real.sqrt (ell m)) := by gcongr
    _ = _ := by rw [mul_left_comm,← sq,Real.sq_sqrt he.le]

/-- Fixed slack for finite polynomial factors in the analytic arguments. -/
structure Regular (m : ℕ) : Prop where
  room : Room m
  logs : 10000000000 * Real.log m ^ 6 ≤ width m
  order : 10000000000 * (cap m:ℝ) ≤ width m ^ 2

theorem regular_eventually : ∀ᶠ m : ℕ in atTop, Regular m := by
  filter_upwards [room_eventually, log_pow_width 6 (by norm_num : (0:ℝ) < 1/10000000000),
    cap_width (by norm_num : (0:ℝ) < 10000000000)] with m h hu hk
  exact ⟨h,by linarith,hk⟩

theorem Regular.ge (h : Regular m) : 2 ≤ m := (by decide : 2 ≤ 64).trans h.room.1

theorem Regular.log_one (h : Regular m) : 1 ≤ Real.log m := by
  have hh : (2:ℝ)^2 ≤ m := by exact_mod_cast (show 2^2 ≤ m by have := h.room.1; omega)
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow] at he
  push_cast at he
  linarith [Real.log_two_gt_d9]

theorem Regular.log (h : Regular m) {d : ℕ} (hd : d ≤ 6) :
    10000000000 * Real.log m ^ d ≤ width m :=
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.log_one hd) (by norm_num)) h.logs

theorem Regular.small (h : Regular m) : 10000000000 * Real.log m ≤ width m := by
  simpa using h.log (d := 1) (by decide)

theorem Regular.order_le (h : Regular m) (hk : k ≤ cap m) :
    10000000000 * (k:ℝ) ≤ width m ^ 2 :=
  le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by norm_num)) h.order

end
end Arithmetic
