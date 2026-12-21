import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

open Finset

namespace Margin

def harmonic (N : ℕ) : ℝ := ∑ j ∈ range N, 1 / ((j : ℝ)+1)
def logFactor (N : ℕ) : ℝ := 1 + Real.log N

theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x+1) ≤ Real.log (x+1) - Real.log x := by
  have hp : 0 < x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hx.ne' hp.ne'] at h
  have e : x / (x+1) - 1 = -(1 / (x+1)) := by field_simp
  linarith

theorem harmonic_le {N : ℕ} (hN : 0 < N) : harmonic N ≤ logFactor N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp [harmonic, logFactor]
    have hn : 0 < n := Nat.pos_of_ne_zero hz
    have e : harmonic (n+1) = harmonic n + 1 / ((n : ℝ)+1) := sum_range_succ _ _
    rw [e, logFactor, Nat.cast_add, Nat.cast_one]
    have t := ih hn
    unfold logFactor at t
    linarith only [t, log_step (by exact_mod_cast hn : (0 : ℝ) < n)]

theorem logFactor_pos {N : ℕ} (hN : 0 < N) : 0 < logFactor N := by
  have e := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from hN) : (1 : ℝ) ≤ N)
  unfold logFactor
  linarith

end Margin
