import LocalXII.RateCost
import LocalXII.Payment

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {s t k n D : ℕ}

def shareCost (m : ℕ → ℕ) (s t : ℕ) : ℝ :=
  m t * (min 1 ((t.totient:ℝ)/s.totient) * Real.log (primeRatio s t))

def neighborCost (m : ℕ → ℕ) (s D : ℕ) : ℝ := ∑ t ∈ Icc 1 D, shareCost m s t

theorem cross_ceiling (hs : 0 < s) (m : ℕ → ℕ) (D : ℕ) :
    Real.log (cross m D s) ≤ neighborCost m s D + Real.log s := by
  rw [cross,Real.log_prod _ _ (fun t _ => (factor_pos _ _ _).ne')]
  refine le_trans (sum_le_sum (fun t ht =>
    log_factor_ceiling hs (mem_Icc.mp ht).1 m)) ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (down_sum hs _)

theorem other_eq (no : ¬IsPrimePow s) (ne : s ≠ 1) (n k D : ℕ) :
    neighborCost (b n k) s D = ∑ t ∈ neighbors s D, shareCost (b n k) s t := by
  symm
  apply sum_subset (filter_subset _ _)
  intro t ht bad
  rw [mem_filter] at bad
  unfold shareCost
  by_cases z : b n k t = 0
  · simp [z]
  by_cases one : t = 1
  · subst t
    simp [primeRatio,no,ne]
  have pt : IsPrimePow t := by
    by_contra q
    exact z (b_non one q)
  have dn : ¬ s ∣ t := fun h => no (pt.dvd h ne)
  have ex : ¬ (t ∣ s ∧ IsPrimePow (s/t)) := fun e => bad ⟨ht,pt,e⟩
  simp [primeRatio,dn,ex]

theorem other_bound (no : ¬IsPrimePow s) (ne : s ≠ 1) (hk : 0 < k) (n D : ℕ) :
    neighborCost (b n k) s D ≤ rate n k/2 := by
  rw [other_eq no ne]
  refine (sum_le_card_nsmul _ _ (rate n k/4) ?_).trans ?_
  · intro t h
    obtain ⟨pp,dt,du⟩ := (mem_filter.mp h).2
    have dn : ¬s ∣ t := fun h => no (pp.dvd h ne)
    rw [shareCost,primeRatio,if_neg (fun e => dn e.1),if_pos ⟨dt,du⟩]
    refine le_trans ?_ (pair_fee (n:=n) hk pp dt du)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.log_natCast_nonneg _)) (by positivity)
  · rw [nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_right (show ((neighbors s D).card:ℝ) ≤ 2 by
      exact_mod_cast two_neighbors no D) (by exact (div_nonneg (rate_pos n hk).le
        (by norm_num)) : 0 ≤ rate n k / 4)
    linarith

end Spec

end
end LocalXII
