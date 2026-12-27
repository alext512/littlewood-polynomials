import LocalXII.PowerRow

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {n k D s t : ℕ}

theorem weight_bound (n t : ℕ) (hk : 0 < k) : b n k t * t.totient ≤ 8*k := by
  by_cases ne : t = 1
  · simp [ne]
    omega
  by_cases z : b n k t = 0
  · simp [z]
  obtain ⟨pp,lt,_⟩ := b_act hk ne (Nat.pos_of_ne_zero z)
  have pos := rate_pos n hk
  have bound := power_bound pos pp lt.le
  have l : Real.sqrt t ≤ (4*k:ℝ) / rate n k :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,bound⟩
  have ll : (4*k:ℝ)/rate n k ≤ 4 * rate n k := by
    have low := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_rate n k) 2
    rw [Real.sq_sqrt (by positivity)] at low
    rw [div_le_iff₀ pos]
    linarith
  have ln : Real.log t.minFac ≤ 8*rate n k := calc
    _ ≤ Real.log (t:ℝ) := Real.log_le_log (by exact_mod_cast Nat.minFac_pos _)
      (by exact_mod_cast Nat.minFac_le pp.pos)
    _ = 2 * Real.log (Real.sqrt t) := by rw [Real.log_sqrt (by positivity)]; ring
    _ ≤ 8 * rate n k := by linarith [Real.log_le_self (Real.sqrt_nonneg (t:ℝ))]
  have bm : (b n k t:ℝ) * t.totient ≤ 8*k := by
    apply le_of_mul_le_mul_right _ pos
    exact (fee hk pp).trans ((mul_le_mul_of_nonneg_left ln
      (Nat.cast_nonneg (α:=ℝ) k)).trans_eq (by ring))
  exact_mod_cast bm

theorem cost_prime (hs : s ∈ Icc 1 D) (pp : IsPrimePow s) (n : ℕ) (hk : 0 < k) :
    cross (b n k) D s ≤ Z n k * (D:ℝ)^2 * (Z n k * D)^(b n k s) := by
  have hd : 0 < D := pp.pos.trans_le (mem_Icc.mp hs).2
  have l : Real.log s ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast (mem_Icc.mp hs).2)
  have h := power_row hs pp n hk
  have z : 0 < Z n k := Real.exp_pos _
  apply (Real.log_le_log_iff (F167.cross_pos _ _ _) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul z.ne' (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul z.ne' (by positivity),Z,Real.log_exp]
  push_cast
  linarith only [cross_ceiling pp.pos (b n k) D,h,l,
    mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (b n k s))]

theorem cost_other (hs : s ∈ Icc 1 D) (np : ¬IsPrimePow s) (ne : s ≠ 1)
    (n : ℕ) (hk : 0 < k) : cross (b n k) D s ≤ Z n k * D := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have hd : 0 < D := pos.trans le
  have z : 0 < Z n k := Real.exp_pos _
  apply (Real.log_le_log_iff (F167.cross_pos _ _ _) (by positivity)).mp
  rw [Real.log_mul z.ne' (by positivity),Z,Real.log_exp]
  have l : Real.log s ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)
  linarith only [cross_ceiling pos (b n k) D, other_bound np ne hk n D,l,rate_pos n hk]

end Spec

end
end LocalXII
