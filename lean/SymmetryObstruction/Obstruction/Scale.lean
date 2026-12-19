import Obstruction.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic

namespace Obstruction
open Finset

/-! A finite threshold for the class-size inputs of (2).
It suffices that the upper margin removes one full block. -/

variable {n s : ℕ} {δ : ℝ}

theorem even_of_dyadic (h : 28*s+4+200 ≤ 2 ^ n.factorization 2) : n % 2 = 0 := by
  have a : 0 < n.factorization 2 := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no, pow_zero] at h
    omega
  have d : 2 ∣ n := (show 2 ∣ 2 ^ n.factorization 2 from
    dvd_pow_self _ a.ne').trans (Nat.ordProj_dvd n 2)
  exact Nat.mod_eq_zero_of_dvd d

theorem scale (even : n % 2 = 0) (rem : n%29 = 18 ∨ n%29 = 11)
    (margin : 29 ≤ δ * (29:ℝ)^(s+1))
    (lo : (1+δ)*(29:ℝ)^(s+1) ≤ n)
    (hi : (n:ℝ) ≤ (2-δ)*29^(s+1)) : Layout n s := by
  have a : 29*(29:ℝ)^s ≤ n := by linarith [pow_succ (29:ℝ) s]
  have b : (n:ℝ) + 29 ≤ 58*29^s := by linarith [pow_succ (29:ℝ) s]
  exact from_length even rem (by exact_mod_cast a) (by exact_mod_cast b)

end Obstruction
