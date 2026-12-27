import LocalXII.Geometric

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {s t k n D : ℕ}

theorem cost_one (pp : IsPrimePow s) (n k : ℕ) :
    shareCost (b n k) s 1 = score k s := by
  have neg : ¬s ∣ 1 := fun h => pp.ne_one (Nat.dvd_one.mp h)
  have ps := Nat.totient_pos.mpr pp.pos
  have hv : (1:ℝ) ≤ s.totient := by exact_mod_cast ps
  simp [shareCost,b_one,score,primeRatio,neg,pp,
    min_eq_right (inv_le_one_of_one_le₀ hv)]
  ring

theorem cost_identity (hs : 0 < s) (ht : 0 < t) (f : ℕ → ℕ) :
    s.totient * shareCost f s t = edge s t * heft f t := by
  rw [edge_mul ht,weight_identity hs ht,shareCost,mul_left_comm]

theorem share_limit (ps : IsPrimePow s) (pt : IsPrimePow t) (n : ℕ) (hk : 0 < k) :
    shareCost (b n k) s t ≤ ((b n k s:ℝ)+1) * edge s t := by
  have pos : (0:ℝ) < s.totient := by exact_mod_cast Nat.totient_pos.mpr ps.pos
  by_cases same : s.minFac = t.minFac
  · have h := b_next (n:=n) hk ps
    rw [score,div_le_iff₀ pos,same] at h
    have hu := (fee (n:=n) hk pt).trans h
    have l : heft (b n k) t ≤ ((b n k s:ℝ)+1) * s.totient := by
      apply le_of_mul_le_mul_right _ (rate_pos n hk)
      unfold heft
      linarith only [hu]
    apply le_of_mul_le_mul_left _ pos
    rw [cost_identity ps.pos pt.pos]
    exact (mul_le_mul_of_nonneg_left l (edge_nonneg _ _)).trans_eq (by ring)
  · have z : primeRatio s t = 1 := by
      rw [primeRatio,if_neg (fun h => same (same_base ps pt h.1)),
        if_neg (fun h => same (same_base pt ps h.1).symm)]
    simp only [shareCost,z,Nat.cast_one,Real.log_one,mul_zero]
    exact mul_nonneg (by positivity) (edge_nonneg _ _)

theorem power_row (hs : s ∈ Icc 1 D) (pp : IsPrimePow s) (n : ℕ) (hk : 0 < k) :
    neighborCost (b n k) s D ≤ ((b n k s:ℝ)+1) * (rate n k + Real.log s) := by
  let A := ((Icc 1 D).erase 1).filter IsPrimePow
  have a (t) (ht : t ∈ A) := (mem_filter.mp ht).2
  have lo (t) (ht : t ∈ A) := (mem_Icc.mp (mem_erase.mp (mem_filter.mp ht).1).2).2
  have one : 1 ∈ Icc 1 D := mem_Icc.mpr ⟨le_rfl,(mem_Icc.mp hs).1.trans (mem_Icc.mp hs).2⟩
  have low := down_sum pp.pos (insert 1 A)
  have bad : 1 ∉ A := fun h => (a 1 h).ne_one rfl
  rw [sum_insert bad,downCost,if_pos (one_dvd _),Nat.div_one,
    ArithmeticFunction.vonMangoldt_apply,if_pos pp] at low
  have high := higher_sum pp A a lo
  have h : ∑ t ∈ A, edge s t ≤ Real.log s := by
    simp only [edge,sum_add_distrib]
    linarith only [low,high]
  have z : ∑ t ∈ A, shareCost (b n k) s t =
      ∑ t ∈ (Icc 1 D).erase 1, shareCost (b n k) s t := by
    apply sum_filter_of_ne
    intro t ht ne
    by_contra q
    simp [shareCost,b_non (mem_erase.mp ht).1 q] at ne
  rw [neighborCost,← sum_erase_add _ _ one,← z,cost_one pp,mul_add,add_comm]
  exact add_le_add (b_next hk pp) ((sum_le_sum (fun t ht =>
    share_limit pp (a t ht) n hk)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by positivity)))

end Spec

end
end LocalXII
