import LocalXII.FirstOffer
import Arithmetic.ShortSums

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec
open scoped Classical
variable {s t k n D : ℕ}

def shortPowers (k : ℕ) := (Icc 1 (radius k)).filter IsPrimePow

def shortFee (t : ℕ) := (Real.log t.minFac)^2 / t.totient

theorem share_first (pt : IsPrimePow t) (hk : 0 < k) (n : ℕ) :
    shareCost (b n k) 1 t ≤ (k:ℝ) / rate n k * shortFee t := by
  have neg : ¬t ∣ 1 := fun h => pt.ne_one (Nat.dvd_one.mp h)
  have ps : (0:ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr pt.pos
  have hv : (1:ℝ) ≤ t.totient := by exact_mod_cast Nat.totient_pos.mpr pt.pos
  have eq : shareCost (b n k) 1 t = (b n k t:ℝ)*Real.log t.minFac := by
    simp [shareCost,primeRatio,neg,pt,min_eq_left hv]
  rw [eq,shortFee,div_mul_div_comm,le_div_iff₀ (mul_pos (rate_pos n hk) ps)]
  exact le_trans (le_of_eq (by ring :
      (b n k t:ℝ)*Real.log t.minFac*(rate n k*t.totient) =
      (b n k t:ℝ)*t.totient*rate n k*Real.log t.minFac))
    ((mul_le_mul_of_nonneg_right (fee hk pt) (Real.log_natCast_nonneg t.minFac)).trans_eq (by ring))

theorem at_one_price (hk : 0 < k) (n D : ℕ) :
    neighborCost (b n k) 1 D ≤ (k:ℝ)/rate n k * ∑ t ∈ shortPowers k, shortFee t := by
  let S := Icc 1 D ∩ shortPowers k
  have reduce : neighborCost (b n k) 1 D = ∑ t ∈ S, shareCost (b n k) 1 t := by
    symm
    apply sum_subset inter_subset_left
    intro t ht bad
    by_cases q : t = 1
    · simp [q,shareCost,primeRatio]
    have z : b n k t = 0 := by
      by_contra x
      obtain ⟨p,_,le⟩ := b_act hk q (Nat.pos_of_ne_zero x)
      exact bad (mem_inter.mpr ⟨ht,mem_filter.mpr ⟨mem_Icc.mpr ⟨p.pos,le⟩,p⟩⟩)
    simp [shareCost,z]
  rw [reduce,mul_sum]
  refine le_trans (b:=∑ t ∈ S, (k:ℝ)/rate n k * shortFee t)
    (sum_le_sum fun t ht => share_first (mem_filter.mp (mem_inter.mp ht).2).2 hk n) ?_
  apply sum_le_sum_of_subset_of_nonneg inter_subset_right
  intro t _ _
  have := rate_pos n hk
  unfold shortFee
  positivity

end Spec

end
end LocalXII
