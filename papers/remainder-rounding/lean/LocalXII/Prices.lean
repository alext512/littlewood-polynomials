import F167.Weights

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

variable {m b : ℕ → ℕ} {D s t c : ℕ}

theorem log_factor_ceiling (hs : 0 < s) (ht : 0 < t) (b : ℕ → ℕ) :
    Real.log (factor b s t) ≤
    b t * (min 1 ((t.totient:ℝ)/s.totient) * Real.log (primeRatio s t)) + downCost s t := by
  have ps : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  rw [F167.factor,Nat.cast_pow,Real.log_pow]
  by_cases up : s ∣ t ∧ IsPrimePow (t/s)
  · have le : (s.totient:ℝ) ≤ t.totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd up.1)
    rw [min_eq_left ((one_le_div ps).mpr le),mul_one,Nat.ceil_natCast,one_mul]
    exact le_add_of_nonneg_right (down_nonneg _ _)
  by_cases low : t ∣ s ∧ IsPrimePow (s/t)
  · have same : downCost s t = Real.log (primeRatio s t) := by
      rw [downCost,if_pos low.1,ArithmeticFunction.vonMangoldt_apply,if_pos low.2,
        primeRatio,if_neg up,if_pos low]
    rw [same,← mul_assoc,← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.ceil_lt_add_one (by positivity)).le (Real.log_natCast_nonneg _)
  rw [primeRatio,if_neg up,if_neg low,Nat.cast_one,Real.log_one,mul_zero,mul_zero,mul_zero,
    zero_add]
  exact down_nonneg _ _

/-- Each rounded excess is at most its row budget plus one descending prime charge. -/
theorem log_factor_growth (hs : 0 < s) (ht : 0 < t)
    (budget : b t * t.totient ≤ m t * t.totient + c * s.totient) :
    Real.log (factor b s t) ≤ Real.log (factor m s t) + c * edge s t + downCost s t := by
  have ps : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  refine (log_factor_ceiling hs ht b).trans (add_le_add_right ?_ _)
  have he : heft b t ≤ heft m t + c * (s.totient:ℝ) := by
    unfold heft
    exact_mod_cast budget
  have step := mul_le_mul_of_nonneg_left he (edge_nonneg s t)
  rw [mul_add] at step
  have hh := step.trans (add_le_add_right (factor_bound hs ht m) _)
  rw [edge_mul ht,weight_identity hs ht] at hh
  apply le_of_mul_le_mul_left _ ps
  linarith only [hh]

theorem cross_growth (hs : s ∈ Icc 1 D)
    (budget : ∀ t ∈ Icc 1 D, b t * t.totient ≤ m t * t.totient + c * s.totient) :
    cross b D s ≤ cross m D s * (D:ℝ)^(5*c+1) := by
  obtain ⟨pos,le⟩ := mem_Icc.mp hs
  have pd : 0 < D := pos.trans le
  apply (Real.log_le_log_iff (F167.cross_pos _ _ _) (mul_pos (F167.cross_pos _ _ _) (by positivity))).mp
  rw [Real.log_mul (F167.cross_pos _ _ _).ne' (by positivity),Real.log_pow,cross,cross,
    Real.log_prod _ _ (fun t _ => (factor_pos _ _ _).ne'),
    Real.log_prod _ _ (fun t _ => (factor_pos _ _ _).ne')]
  refine (sum_le_sum (s := Icc 1 D) (fun t ht =>
    log_factor_growth pos (mem_Icc.mp ht).1 (budget t ht))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  push_cast
  have hd := (down_sum pos (Icc 1 D)).trans
    (Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le : (s:ℝ) ≤ D))
  linarith only [hd, mul_le_mul_of_nonneg_left (edge_five hs (Subset.refl _))
    (Nat.cast_nonneg (α:=ℝ) c)]

end
end LocalXII
