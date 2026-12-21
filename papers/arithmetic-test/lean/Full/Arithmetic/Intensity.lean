import Arithmetic.Cap
import Arithmetic.Sizes

/-! Scale comparisons and the compact order parameter of §17. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

def intensity (m k : ℕ) := (k:ℝ) * Real.log (scale m) / (scale m)^2
def ratio (m k d : ℕ) := score k d / scale m

variable {m k : ℕ}

theorem scale_atTop : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*b))]
    with m hm
  exact le_trans (by linarith : b ≤ (m:ℝ)/2) (scale_half m)

theorem log_scale_atTop : Tendsto (fun m => Real.log (scale m)) atTop atTop :=
  Real.tendsto_log_atTop.comp scale_atTop

theorem ell_log (hm : 2 ≤ m) : Real.log m ≤ 2*(ell m:ℝ) := by
  have hh : (m:ℝ) < 2^(ell m+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have he := Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) hh.le
  rw [Real.log_pow] at he
  push_cast at he
  have hp : (1:ℝ) ≤ ell m := by exact_mod_cast ell_pos hm
  nlinarith [Real.log_two_lt_d9]

theorem ell_log_bound (hm : 2 ≤ m) (hk : k ≤ cap m) :
    (k:ℝ)*Real.log m ≤ 6*(m:ℝ)^2 := by
  have hp : (0:ℝ) < ell m := by exact_mod_cast ell_pos hm
  have h1 : (k:ℝ) ≤ cap m := by exact_mod_cast hk
  have h2 := h1.trans (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2*(m:ℝ)^2/(ell m:ℝ))).le
  have h3 := (sub_le_iff_le_add.mpr h2)
  rw [le_div_iff₀ hp] at h3
  have h4 : (ell m:ℝ) ≤ m := by exact_mod_cast Nat.log_le_self 2 m
  have h5 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith [mul_le_mul_of_nonneg_left (ell_log hm) (Nat.cast_nonneg (α := ℝ) k),
    le_self_pow₀ h5 (by decide : 2 ≠ 0)]

theorem intensity_range (hm : 4 ≤ m) (hk : k ≤ cap m) :
    intensity m k ∈ Set.Icc (0:ℝ) 24 := by
  have h1 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 1 < scale m := by linarith [scale_half m]
  have hl := Real.log_pos hp
  have hs : 0 < scale m := by linarith
  refine ⟨by unfold intensity; positivity,?_⟩
  rw [intensity,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (Real.log_le_log hs (scale_le m))
    (Nat.cast_nonneg (α := ℝ) k)
  nlinarith [ell_log_bound (by omega) hk, pow_le_pow_left₀ (by positivity) (scale_half m) 2]

theorem height_atTop : Tendsto (fun m => (height m:ℝ)) atTop atTop := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp ell_atTop)
  exact tendsto_atTop_mono (fun _ => Nat.le_ceil _) hh

theorem eps_zero : Tendsto eps atTop (𝓝 0) := by
  have hh := height_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 16)
  change Tendsto (fun m => 1 / (16 * (height m:ℝ))) atTop (𝓝 0)
  simp only [one_div]
  exact hh.inv_tendsto_atTop

theorem ratio_nonneg {d : ℕ} (hm : 0 < m) (hk : 0 < k) (hd : IsPrimePow d) :
    0 < ratio m k d := div_pos (score_pos hk hd) (scale_pos hm)

theorem ratio_retained {a : ℝ} {d : ℕ} (hm : 0 < m) (ha : 0 < a) :
    d ∈ retained m k a ↔ IsPrimePow d ∧ a ≤ ratio m k d := by
  rw [mem_retained hm ha,ratio,le_div_iff₀ (scale_pos hm)]

end
end Arithmetic
