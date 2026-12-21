import Arithmetic.Lists
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.ExponentialBounds

namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {m k : ℕ}

theorem ell_pos (hm : 2 ≤ m) : 0 < ell m := Nat.log_pos (by decide) hm

theorem ell_upper (hm : 0 < m) : (ell m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
  have h : (2:ℝ)^(ell m) ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

theorem height_pos (hm : 2 ≤ m) : 0 < height m := by
  have := ell_pos hm
  exact Nat.ceil_pos.mpr (by positivity)

theorem eps_pos (hm : 2 ≤ m) : 0 < eps m := by
  have := height_pos hm
  unfold eps
  positivity

theorem eps_le (hm : 2 ≤ m) : eps m ≤ 1 / 16 := by
  have hh : (1:ℝ) ≤ height m := by exact_mod_cast height_pos hm
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem allowed_eps (hm : 2 ≤ m) : Allowed m (eps m) :=
  ⟨le_rfl, (eps_le hm).trans (by norm_num)⟩

theorem cap_lower (hm : 2 ≤ m) : 2 * (m:ℝ)^2 ≤ (cap m : ℝ) * ell m :=
  (div_le_iff₀ (by exact_mod_cast ell_pos hm : (0:ℝ) < ell m)).mp (Nat.le_ceil _)

theorem cap_upper (hm : 2 ≤ m) : cap m ≤ 2 * m^2 := by
  apply Nat.ceil_le.mpr
  push_cast
  exact div_le_self (by positivity) (by exact_mod_cast ell_pos hm)

theorem log_upper_edge (m : ℕ) :
    Real.log (2 * (block m : ℝ)) = ((m:ℝ)+1) * Real.log 2 := by
  simpa only [block_succ,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,scale]
    using scale_eq (m+1)

theorem eventually_log_sqrt {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, Real.log m ≤ a * Real.sqrt m := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 2 by norm_num)).def ha
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  rw [Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1/2))] at hn
  exact (le_abs_self _).trans hn

end
end Arithmetic
