import F167.Target

/-! The directed resultant row becomes the exact weight (2) before the integer ceiling in (3). -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {s t D : ℕ}

theorem ratio_pos (s t : ℕ) : 0 < primeRatio s t := by
  unfold primeRatio
  split_ifs
  · exact Nat.minFac_pos _
  · exact Nat.minFac_pos _
  · exact Nat.zero_lt_one

theorem factor_pos (m : ℕ → ℕ) (s t : ℕ) : (0:ℝ) < factor m s t := by
  exact_mod_cast (show 0 < factor m s t from Nat.pow_pos (ratio_pos _ _))

theorem factor_one (m : ℕ → ℕ) (s t : ℕ)
    (h : ¬ (s ∣ t ∧ IsPrimePow (t/s))) (h' : ¬ (t ∣ s ∧ IsPrimePow (s/t))) :
    factor m s t = 1 := by
  simp [factor,primeRatio,h,h']

theorem inactive_factor {m : ℕ → ℕ} {t : ℕ} (ht : m t = 0) (s : ℕ) :
    factor m s t = 1 := by simp [factor,ht]

theorem diagonal_factor (m : ℕ → ℕ) (hs : 0 < s) : factor m s s = 1 := by
  have hh : ¬ IsPrimePow (s/s) := fun h => h.ne_one (Nat.div_self hs)
  exact factor_one m s s (fun h => hh h.2) (fun h => hh h.2)

theorem weight_identity (hs : 0 < s) (ht : 0 < t) :
    downCost s t * t.totient + downCost t s * s.totient =
      s.totient * (min 1 ((t.totient:ℝ) / s.totient) * Real.log (primeRatio s t)) := by
  have hv : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr hs
  by_cases hu : s ∣ t ∧ IsPrimePow (t/s)
  · have hh : downCost s t = 0 := by
      by_contra hn
      have he := Nat.dvd_antisymm hu.1 (down_iff.mp hn).1
      subst t
      exact hu.2.ne_one (Nat.div_self hs)
    have hφ : (s.totient:ℝ) ≤ t.totient := by
      exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr ht) (Nat.totient_dvd_of_dvd hu.1)
    rw [hh,downCost,if_pos hu.1,ArithmeticFunction.vonMangoldt_apply,if_pos hu.2,
      primeRatio,if_pos hu,min_eq_left ((one_le_div hv).mpr hφ)]
    ring
  · have hh : downCost t s = 0 := by
      by_contra hn
      exact hu (down_iff.mp hn)
    rw [hh,primeRatio,if_neg hu]
    by_cases hd : t ∣ s ∧ IsPrimePow (s/t)
    · have hφ : (t.totient:ℝ) ≤ s.totient := by
        exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hs) (Nat.totient_dvd_of_dvd hd.1)
      rw [downCost,if_pos hd.1,ArithmeticFunction.vonMangoldt_apply,if_pos hd.2,
        if_pos hd,min_eq_right ((div_le_one hv).mpr hφ)]
      field_simp
      ring
    · have hn : downCost s t = 0 := by
        by_contra hx
        exact hd (down_iff.mp hx)
      rw [hn,if_neg hd]
      simp

theorem factor_bound (hs : 0 < s) (ht : 0 < t) (m : ℕ → ℕ) :
    edge s t * heft m t ≤ s.totient * Real.log (factor m s t) := by
  let w := min 1 ((t.totient:ℝ) / s.totient)
  have he := mul_le_mul_of_nonneg_right (Nat.le_ceil ((m t:ℝ)*w))
    (Real.log_natCast_nonneg (primeRatio s t))
  rw [edge_mul ht,weight_identity hs ht,factor,Nat.cast_pow,Real.log_pow]
  unfold w at he
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s.totient)]

def cross (m : ℕ → ℕ) (D s : ℕ) : ℝ := ∏ t ∈ Icc 1 D, (factor m s t:ℝ)

theorem cross_pos (m : ℕ → ℕ) (D s : ℕ) : 0 < cross m D s :=
  prod_pos fun _ _ => factor_pos _ _ _

theorem baseline (m : ℕ → ℕ) (D : ℕ) (hs : 0 < s) :
    row (Icc 1 D) s m ≤ s.totient * Real.log (cross m D s) := by
  rw [row,cross,Real.log_prod _ _ (fun t _ => (factor_pos _ _ _).ne'),mul_sum]
  exact sum_le_sum fun t ht => factor_bound hs (mem_Icc.mp ht).1 m

end
end F167
