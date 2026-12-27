import XII.PartA

/-! The extra degree in A §4 is O(k²/h). The two full parts of a mixed order differ from (8) by at most 2 log s. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k P Q d : ℕ} {A : ℝ}

theorem Range.extra_copies (h : Range n k) (hd : IsPrimePow d) :
    (copies n k d - 1:ℕ) ≤ 2*b n k d := by
  by_cases hb : b n k d = 0
  · rw [copies_pp hd,pureCount,hb]
    split_ifs <;> omega
  have := (h.free hd).2
  omega

theorem Range.extra_cost (h : Range n k) (hd : IsPrimePow d) :
    (↑(copies n k d - 1:ℕ):ℝ)*d.totient ≤
      4*ratioK n k * ArithmeticFunction.vonMangoldt d := by
  have he : (↑(copies n k d - 1:ℕ):ℝ) ≤ 2*(b n k d:ℝ) := by
    exact_mod_cast h.extra_copies hd
  rw [lambda_pp hd,mul_assoc,← depth_phi n k hd,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [h.b_depth hd]) (by positivity)

/-- The extra contribution beyond one copy on the prime-power rows,
uniform even when the displayed finite sum runs past the support. -/
theorem Range.extra_degree (h : Range n k) (ha : Cheb A) (D : ℕ) :
    (∑ d ∈ (Icc 1 D).filter IsPrimePow, (↑(copies n k d - 1:ℕ):ℝ)*d.totient) ≤
      8*A*(k:ℝ)^2 / Real.log n := by
  let S := (Icc 1 D).filter IsPrimePow
  let T := S.filter (fun d => 0 < copies n k d)
  have he : ∀ d ∈ S, (↑(copies n k d - 1:ℕ):ℝ)*d.totient ≠ 0 → 0 < copies n k d := by
    intro d _ hh
    by_contra! h0
    simp [Nat.eq_zero_of_le_zero h0] at hh
  have ht : T ⊆ Icc 1 (2*k) := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_filter.mp hd
    have hp := (mem_filter.mp hl).2
    rw [copies_pp hp] at hu
    exact mem_Icc.mpr ⟨hp.pos,cutoff_power h.pos hp (pure_pos.mp hu)⟩
  have hv := (mass_mono ht).trans (ha.bound _)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hv
  change (∑ d ∈ S, _) ≤ _
  rw [← sum_filter_of_ne he]
  exact (sum_le_sum (s:=T) fun d hd =>
    h.extra_cost (mem_filter.mp (mem_filter.mp hd).1).2).trans (by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left hv (by have := h.ratio_pos; positivity :
        0 ≤ 4*ratioK n k)).trans_eq ?_
      unfold ratioK
      ring)

theorem Pair.full_parts (hp : Pair P Q) (h : Range n k) :
    let U := lowerFee (raised n k) (P*Q) P + lowerFee (raised n k) (P*Q) Q
    mix n k P Q ≤ U ∧ U ≤ mix n k P Q + 2*Real.log (P*Q:ℕ) := by
  have hs := hp.swap.main_cost (raised n k)
  rw [mul_comm Q P] at hs
  have hh (t : ℕ) (ht : IsPrimePow t) :
      (b n k t:ℝ) ≤ raised n k t ∧ (raised n k t:ℝ) ≤ b n k t + (2:ℝ) := by
    rw [raised_of_ne ht.ne_one]
    exact_mod_cast h.free ht
  have hl (t : ℕ) (ht : IsPrimePow t) : rate t ≤ Real.log t := by
    apply le_trans _ (Real.log_le_log (by exact_mod_cast Nat.minFac_pos t : (0:ℝ) < t.minFac)
      (by exact_mod_cast Nat.minFac_le ht.pos))
    exact div_le_self (Real.log_natCast_nonneg t.minFac)
      (by exact_mod_cast Nat.totient_pos.mpr ht.pos : (1:ℝ) ≤ t.totient)
  have hP := rate_pos hp.left
  have hQ := rate_pos hp.right
  dsimp only
  rw [hp.main_cost,hs,mix,Nat.cast_mul,Real.log_mul
    (by exact_mod_cast hp.left.pos.ne') (by exact_mod_cast hp.right.pos.ne')]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right (hh _ hp.left).1 hQ.le)
    (mul_le_mul_of_nonneg_right (hh _ hp.right).1 hP.le),by
      linarith only [mul_le_mul_of_nonneg_right (hh _ hp.left).2 hQ.le,
        mul_le_mul_of_nonneg_right (hh _ hp.right).2 hP.le,hl _ hp.left,hl _ hp.right]⟩

end
end XII
