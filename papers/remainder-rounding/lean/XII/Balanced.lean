import XII.Payments

/-! Both scales in B (2) and the precise exponential gap in §6. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d L r : ℕ} {a A ε γ : ℝ}

theorem Range.active_index (h : Range n k) (hd : 0 < d) (hu : 0 < copies n k d) :
    d ∈ Icc 1 (4*k) := by
  refine mem_Icc.mpr ⟨hd,le_of_not_gt fun he => ?_⟩
  rw [h.cover d he] at hu
  exact lt_irrefl _ hu

theorem Range.active_divisor (h : Range n k) (hd : 0 < d) (hu : 0 < copies n k d)
    {t : ℕ} (ht : t ∣ d) : 0 < copies n k t := by
  by_cases he : t = 1
  · rw [he,copies_one]; exact h.pos
  rw [← raised_of_ne he]
  exact (hu.trans_le (copies_le_raised _ _ _)).trans_le (h.mono t d hd ht)

theorem Range.forced_copies (h : Range n k) (hd : IsPrimePow d) (hb : 0 < b n k d) :
    copies n k d = b n k d + 2 := by
  rw [copies_pp hd,pureCount,if_pos (h.forced_listed hb),if_neg hb.ne']

theorem Family.includes (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, copies (sites P Q r) (demand Q r) (P*Q) = 1 := by
  filter_upwards [h.balance,h.level_small 1 (rate_pos h.left)] with r hb hh
  rw [one_mul] at hh
  apply h.toPair.active
  rw [mix,hb.1]
  linarith only [hh,mul_nonneg (Nat.cast_nonneg (α:=ℝ)
    (b (sites P Q r) (demand Q r) P)) (rate_pos h.right).le]

theorem Family.deep_left (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, rate P/2*r ≤ b (sites P Q r) (demand Q r) P := by
  filter_upwards [h.balance,eventual_linear (rate Q) (half_pos (rate_pos h.left))]
    with r hb hr
  have he := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (b (sites P Q r) (demand Q r) P))
    (rate_short h.right)
  linarith only [hb.2.2,hr,he]

/-- At the deleted root, the two lower factors alone overwhelm the discrepancy. -/
theorem Family.gap (h : Family P Q) (hg : γ < 2*rate P) :
    ∀ᶠ r : ℕ in atTop, 6 * Real.exp (γ*r) <
      2 * Real.exp ((r:ℝ)*rate P + b (sites P Q r) (demand Q r) P*rate Q) := by
  filter_upwards [h.balance,eventual_linear (Real.log 3 + rate Q + 1) (sub_pos.mpr hg)]
    with r hb he
  rw [show (6:ℝ)=2*3 by norm_num,mul_assoc,← Real.exp_log (by norm_num : (0:ℝ)<3),
    ← Real.exp_add]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith only [hb.2.2,he])) (by norm_num)

structure Balanced (P Q r n k L : ℕ) : Prop extends Family P Q, Guards n k, Thin n k L where
  grid : Reserved P Q r n k L
  active : copies n k (P*Q) = 1
  low : b n k Q = r
  depth_le : score k Q ≤ ((r:ℝ)+1/2)*Real.log n

theorem Family.balanced (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, Balanced P Q r (sites P Q r) (demand Q r) (horizon r) := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,h.thin,h.includes,h.balance,h.depth_Q,
    eventually_gt_atTop 0] with r hm ht hs hb hq hr
  exact ⟨h,hm.2,ht,h.reserve_grid hr,hs,hb.1,(div_le_iff₀ hm.1.log_pos).mp hq.2⟩

theorem Balanced.s_pos (h : Balanced P Q r n k L) : 0 < P*Q :=
  Nat.mul_pos h.left.pos h.right.pos

theorem Balanced.s_active (h : Balanced P Q r n k L) : 0 < copies n k (P*Q) := by
  rw [h.active]; decide

theorem Balanced.s_lt (h : Balanced P Q r n k L) : P*Q < L := by
  have hc := h.active
  rw [h.toPair.copies_eq] at hc
  exact h.mixed _ (h.toPair.mixed_iff.mpr (by split_ifs at hc; assumption))

theorem Balanced.q_copies (h : Balanced P Q r n k L) : copies n k Q = r+2 := by
  have hh := h.grid.parameter
  rw [h.forced_copies h.right (by rw [h.low]; exact hh),h.low]

theorem Balanced.s_dvd (h : Balanced P Q r n k L) : P*Q ∣ n :=
  h.grid.dvd (h.active_index h.s_pos h.s_active) (Or.inl h.s_lt.le)

end
end XII
