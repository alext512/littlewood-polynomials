import LocalXII.TwoBases

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {s t k n : ℕ}

theorem log_base (h : IsPrimePow s) :
    Real.log s.minFac ≤ (s.totient:ℝ) * Real.log 2 := by
  have hh := score_bound h 1
  rw [score,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr h.pos),mul_comm _ (s.totient:ℝ)] at hh
  simpa using hh

theorem fee (hk : 0 < k) (pp : IsPrimePow t) :
    (b n k t:ℝ) * t.totient * rate n k ≤ (k:ℝ) * Real.log t.minFac := by
  have h := b_bound (n:=n) hk pp
  rw [score,lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr pp.pos),mul_right_comm] at h
  exact h.le

theorem square_rate (n k : ℕ) : 4*k*(Real.log 2)^2 ≤ rate n k ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (root_le n k) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at h
  norm_num at h
  exact h

theorem pair_fee (hk : 0 < k) (pt : IsPrimePow t) (dt : t ∣ s) (pu : IsPrimePow (s/t)) :
    (b n k t:ℝ) * ((t.totient:ℝ)/s.totient * Real.log (s/t).minFac) ≤ rate n k / 4 := by
  have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; have p := pu.pos; simp [h] at p)
  have st : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  have p := rate_pos n hk
  have h := Nat.totient_super_multiplicative t (s/t)
  rw [Nat.mul_div_cancel' dt] at h
  have small : Real.log t.minFac * Real.log (s/t).minFac ≤ (s.totient:ℝ) * Real.log 2 ^ 2 := calc
    _ ≤ t.totient * Real.log 2 * ((s/t).totient * Real.log 2) :=
      mul_le_mul (log_base pt) (log_base pu) (Real.log_natCast_nonneg _) (by positivity)
    _ = ((t.totient:ℝ)*(s/t).totient) * Real.log 2 ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (fee (n:=n) hk pt)
    (Real.log_natCast_nonneg (s/t).minFac)
  have h₂ := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) k)
  have h₃ := mul_le_mul_of_nonneg_left (square_rate n k) st.le
  apply le_of_mul_le_mul_right _ p
  field_simp
  rw [div_le_div_iff₀ st (by norm_num)]
  linarith only [h₁,h₂,h₃]

end Spec

end
end LocalXII
