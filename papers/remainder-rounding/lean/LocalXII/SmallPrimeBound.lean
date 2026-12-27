import LocalXII.SmallPrimeSum

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open scoped Classical
variable {s t k n D : ℕ}

theorem fee_majorant (_hk : 0 < k) (t : ℕ) (ht : t ∈ shortPowers k) :
    shortFee t ≤ 2 * (4 * Real.log (2*(k:ℝ)))^2 * (t:ℝ)⁻¹ := by
  obtain ⟨le,pt⟩ := mem_filter.mp ht
  have p := pt.pos
  have h : Real.log t.minFac ≤ 4 * Real.log (2*(k:ℝ)) := by
    have e := (Nat.minFac_le p).trans (mem_Icc.mp le).2
    have z := Real.log_le_log (show (0:ℝ) < t.minFac by exact_mod_cast Nat.minFac_pos _)
      (Nat.cast_le.mpr e)
    simpa only [radius,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow] using z
  have pos : (0:ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr p
  have q : (t:ℝ) ≤ 2*t.totient := by exact_mod_cast twice_totient pt
  rw [shortFee,← div_eq_mul_inv,div_le_div_iff₀ pos (by positivity)]
  have l := pow_le_pow_left₀ (Real.log_natCast_nonneg _) h 2
  exact (mul_le_mul l q (by positivity) (sq_nonneg _)).trans_eq (by ring)

theorem power_sum (hk : 0 < k) :
    (∑ t ∈ shortPowers k, shortFee t) ≤ 320 * (Real.log (2*(k:ℝ)))^3 := by
  have h : (radius k:ℝ) + 1 ≤ (2*(k:ℝ))^5 := by
    have hl : 1 ≤ (2*k)^4 := Nat.one_le_pow _ _ (by omega)
    rw [radius,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact_mod_cast (show (2*k)^4 + 1 ≤ (2*k)^5 by
      rw [show 5=4+1 by decide,pow_succ (2*k) 4]
      nlinarith [Nat.mul_le_mul_right ((2*k)^4) (show 2 ≤ 2*k by omega)])
  have log := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_ofNat] at log
  refine (sum_le_sum (fee_majorant hk)).trans ?_
  rw [← mul_sum]
  have e : ∑ t ∈ shortPowers k, (t:ℝ)⁻¹ ≤ 2 * (5 * Real.log (2*(k:ℝ))) :=
    (harmonic_le (filter_subset _ _)).trans (by gcongr)
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq (by ring)

theorem first_harmonic (hk : 0 < k) (n D : ℕ) :
    neighborCost (b n k) 1 D ≤ (k:ℝ)/rate n k * (320 * Real.log (2*(k:ℝ))^3) :=
  (at_one_price hk n D).trans
    (mul_le_mul_of_nonneg_left (power_sum hk) (div_nonneg (by positivity) (rate_pos n hk).le))

end Spec

end
end LocalXII
