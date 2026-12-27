import XII.DegreeCost

/-! Strict eventual negativity of the upper log budget at one, every forced power and every listed mixed order. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k P Q d : ℕ} {A C : ℝ}

/-- The -log n term remaining after the factorial cancellation. -/
theorem Range.forced_remainder (h : Range n k) (ha : Cheb A) (hd : IsPrimePow d)
    (hb : 0 < b n k d) :
    budget n k d ≤ -Real.log n + 44*level k + (80+8*A)*ratioK n k := by
  have he := h.forced_listed hb
  have hl : Real.log d ≤ level k := Real.log_le_log (by exact_mod_cast hd.pos)
    (by exact_mod_cast cutoff_power h.pos hd he)
  have hu : (b n k d:ℝ) ≤ 2*ratioK n k :=
    (h.b_depth hd).trans (mul_le_mul_of_nonneg_left (h.depth_le hd) (by norm_num))
  have hv : (b n k d:ℝ)*Real.log d ≤ 32*ratioK n k := by
    linarith [h.depth_log hd,h.depth_pos hd,mul_le_mul_of_nonneg_right
      (h.b_depth hd) (Real.log_natCast_nonneg d)]
  have hw := overhead_le (by omega : 0 < b n k d + 2)
  rw [show b n k d + 2 - 1 = b n k d + 1 by omega,Nat.cast_add,Nat.cast_ofNat] at hw
  rw [budget,raised_pp hd,pureCount,if_pos he,if_neg hb.ne',Nat.cast_add,Nat.cast_ofNat]
  linarith only [hu,hv,hw,hl,h.total_rough ha hd,h.maximal hd,level_half h.pos]

theorem Mild.strict_identity (h : Mild n k A) : budget n k 1 < 0 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.pos
  have hl : Real.log ((k:ℝ)+1) ≤ level k := Real.log_le_log (by positivity) (by linarith)
  rw [budget,raised_one,overhead,Nat.cast_one,Real.log_one,mul_zero,add_zero,
    Nat.cast_add,Nat.cast_one,max_eq_right (by linarith),Real.log_mul (by norm_num) (by positivity)]
  have he : Real.log 6 + Real.log ((k:ℝ)+1) ≤ 6 + level k :=
    add_le_add (Real.log_le_self (by norm_num)) hl
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ (k:ℝ)+1 by positivity)
  linarith [h.one_bound,h.loose,h.cheb.ge,sq_nonneg (level k),level_pos h.pos,
    mul_le_mul_of_nonneg_right h.loose (Nat.cast_nonneg (α:=ℝ) k)]

theorem Cheb.bigger (ha : Cheb A) : Cheb (2*A+32) :=
  ⟨by linarith [ha.ge],fun d => (ha.bound d).trans
    (mul_le_mul_of_nonneg_right (by linarith [ha.ge]) (by positivity))⟩

theorem strict_costs (hc : 0 < C) (ha : Cheb A) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 0 < k → InWindow C n k →
      budget n k 1 < 0 ∧
      (∀ d, IsPrimePow d → 0 < b n k d → budget n k d < 0) ∧
      (∀ P Q, Pair P Q → level k ≤ mix n k P Q → budget n k (P*Q) < 0) := by
  filter_upwards [uniform_window hc ha.bigger] with n hn
  intro k hk hw
  have h := (hn k hk hw).1
  have ht : (80+8*A)*ratioK n k ≤ Real.log n / 2 := by
    linarith [h.small,h.ratio_pos,mul_pos ha.pos h.ratio_pos]
  have hl : 44*level k < Real.log n / 2 := by
    linarith [h.loose,ha.ge,sq_nonneg (level k-2),level_pos hk]
  refine ⟨h.strict_identity,fun d hd hb => (h.forced_remainder ha hd hb).trans_lt
    (by linarith),?_⟩
  intro P Q hp hu
  have hx : Real.log (P*Q:ℕ) ≤ 2*level k :=
    (Real.log_le_log (by exact_mod_cast Nat.mul_pos hp.left.pos hp.right.pos)
      (by exact_mod_cast h.mix_four hp hu : (↑(P*Q:ℕ):ℝ) ≤ (↑(4*k:ℕ):ℝ))).trans (log_four hk)
  rw [budget,raised_of_ne hp.ne,hp.copies_eq,if_pos hu,Nat.cast_one]
  linarith [h.total_mix hp,h.mix_small hp,h.ratio_pos,mul_pos ha.pos h.ratio_pos,
    overhead_one,level_half hk]

end
end XII
