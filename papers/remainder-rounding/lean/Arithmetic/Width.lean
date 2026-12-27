import Arithmetic.Aggregate

/-! Margins on a logarithmic scale. A fixed power of m fits under any
fixed positive exponential fraction of the width ε log X. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

def width (m : ℕ) := eps m * scale m
def delta (m : ℕ) (a : ℝ) := (block m : ℝ)^(-1+a+eps m)

variable {m : ℕ} {a : ℝ}

theorem scale_half (m : ℕ) : (m:ℝ) / 2 ≤ scale m := by
  rw [scale_eq,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)

theorem scale_le (m : ℕ) : scale m ≤ m := by
  rw [scale_eq]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem width_pos (hm : 2 ≤ m) : 0 < width m :=
  mul_pos (eps_pos hm) (scale_pos (by omega))

theorem height_upper (hm : 2 ≤ m) :
    (height m : ℝ) ≤ 2 * (ell m:ℝ) ^ ((1:ℝ)/4) := by
  have he : (1:ℝ) ≤ ell m := by exact_mod_cast ell_pos hm
  have hu := Real.one_le_rpow he (by norm_num : (0:ℝ) ≤ 1/4)
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith)

theorem width_sqrt (hm : 2 ≤ m) : Real.sqrt m / 64 ≤ width m := by
  have he : (1:ℝ) ≤ ell m := by exact_mod_cast ell_pos hm
  have hl : ell m ≤ m := Nat.log_le_self _ _
  have hh : (height m:ℝ) ≤ 2 * Real.sqrt m := by
    refine (height_upper hm).trans ?_
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le he (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) (by norm_num))
  have hp := height_pos hm
  rw [width,eps,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  have he' := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg m)
  nlinarith [scale_half m,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) m)]

theorem width_atTop : Tendsto width atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((64*b)^2))] with m hm h
  refine le_trans ?_ (width_sqrt hm)
  rw [le_div_iff₀' (by norm_num)]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h)

theorem small_log_width (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, Real.log m ≤ a * width m := by
  filter_upwards [eventually_ge_atTop 2,eventually_log_sqrt
    (show 0 < a / 64 by positivity)] with m hm hh
  exact hh.trans (by linarith [mul_le_mul_of_nonneg_left (width_sqrt hm) ha.le])

theorem poly_le_width (d : ℕ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^d ≤ Real.exp (a * width m) := by
  filter_upwards [small_log_width (show 0 < a/((d:ℝ)+1) by positivity),
    eventually_ge_atTop 2] with m h hm
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Real.log_exp]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  linarith [Real.log_nonneg hm']

theorem delta_pos (m : ℕ) (a : ℝ) : 0 < delta m a :=
  Real.rpow_pos_of_pos (by exact_mod_cast block_pos m) _

theorem delta_le_margin (m : ℕ) (a : ℝ) : delta m a ≤ margin m a := by
  rw [delta,block_pow,margin,← Real.rpow_intCast,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (-1+a+eps m)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.le_ceil _)

theorem margin_lt (m : ℕ) (a : ℝ) : margin m a < 2 * delta m a := by
  rw [delta,block_pow,margin,← Real.rpow_intCast,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (-1+a+eps m),mul_comm (2:ℝ)]
  rw [← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Int.ceil_lt_add_one _)

theorem delta_exp (m : ℕ) (a : ℝ) :
    (block m : ℝ) * delta m a = Real.exp (a * scale m + width m) := by
  have hp : (0:ℝ) < block m := by exact_mod_cast block_pos m
  rw [delta,Real.rpow_def_of_pos hp,← Real.exp_log hp]
  rw [Real.log_exp,← Real.exp_add,scale,width,scale]
  congr 1
  ring

end
end Arithmetic
