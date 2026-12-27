import LocalXII.Break

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec

variable {n k d j : ℕ}

theorem twoRate_pos (hk : 0 < k) (hj : 0 < j) : 0 < logTwoRate k j := by
  unfold logTwoRate
  exact div_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))) (by positivity)

theorem score_bound (hd : IsPrimePow d) (k : ℕ) :
    score k d ≤ (k:ℝ) * Real.log 2 := by
  have prime_min := Nat.minFac_prime hd.ne_one
  have hh : d.minFac ≤ 2 ^ d.totient := by
    refine le_trans (b := 2 ^ (d.minFac-1)) ?_ ?_
    · have h := Nat.lt_two_pow_self (n:=d.minFac-1)
      omega
    · apply Nat.pow_le_pow_right (by decide)
      obtain ⟨p,i,hp,rfl⟩ := power_cases hd
      rw [Nat.pow_minFac (Nat.succ_ne_zero _),hp.minFac_eq,Nat.totient_prime_pow_succ hp]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have bound : Real.log d.minFac ≤ (d.totient:ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast prime_min.pos)
    exact_mod_cast hh
  rw [score,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hd.pos),mul_right_comm,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem maxB (n : ℕ) (hk : 0 < k) : IsGreatest (logRates n k) (logB n k) := by
  classical
  let a := logTwoRate k (r n k)
  have pos : 0 < a := twoRate_pos hk (r_pos _ _)
  let f := (powers k a).filter (fun d => ¬2 ∣ d ∧ ¬d ∣ n)
  let s := insert a (f.image (score k))
  let b := s.max' (insert_nonempty _ _)
  have mem : b ∈ logRates n k := by
    rcases mem_insert.mp (max'_mem s (insert_nonempty _ _)) with h|h
    · exact Or.inl h
    · obtain ⟨d,hd,e⟩ := mem_image.mp h
      obtain ⟨hd,h2,hn⟩ := mem_filter.mp hd
      exact Or.inr ⟨d,((mem_powers pos).mp hd).1,h2,hn,e.symm⟩
  have hi : b ∈ upperBounds (logRates n k) := by
    have low : a ≤ b := le_max' s _ (mem_insert_self _ _)
    rintro y (e|⟨d,hd,h2,hn,rfl⟩)
    · exact e.le.trans low
    rcases le_total a (score k d) with h|h
    · exact le_max' s _ (mem_insert_of_mem (mem_image.mpr
        ⟨d,mem_filter.mpr ⟨(mem_powers pos).mpr ⟨hd,h⟩,h2,hn⟩,rfl⟩))
    · exact h.trans low
  have hb : logB n k = b := IsGreatest.csSup_eq ⟨mem,hi⟩
  exact hb.symm ▸ (show IsGreatest (logRates n k) b from ⟨mem,hi⟩)

theorem lowB (n : ℕ) (hk : 0 < k) : logTwoRate k (r n k) ≤ logB n k :=
  (maxB n hk).2 (Set.mem_insert _ _)

theorem missB (hk : 0 < k) (hd : IsPrimePow d) (ho : ¬2 ∣ d) (miss : ¬d ∣ n) :
    score k d ≤ logB n k :=
  (maxB n hk).2 (Or.inr ⟨d,hd,ho,miss,rfl⟩)

theorem B_one (n : ℕ) (hk : 0 < k) : 1 < B n k :=
  Real.one_lt_exp_iff.mpr ((twoRate_pos hk (r_pos n k)).trans_le (lowB n hk))

end Spec

end
end LocalXII
