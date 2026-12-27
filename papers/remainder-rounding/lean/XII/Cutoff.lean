import XII.Pairs

/-! The actual size guard gives a linear cutoff even for mixed orders. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d P Q : ℕ}

theorem cutoff_base (hk : 0 < k) (hd : IsPrimePow d) (hs : level k ≤ score k d) :
    d.minFac ≤ 2*k := by
  obtain ⟨p,i,hp,rfl⟩ := power_cases hd
  rw [minFac_pow_succ hp]
  by_contra! h
  have ht := Nat.totient_pos.mpr (pow_pos hp.pos (i+1))
  rw [score,minFac_pow_succ hp,le_div_iff₀ (by positivity)] at hs
  have hφ : (p:ℝ)-1 ≤ (p^(i+1)).totient := by
    have hu : p-1 ≤ (p^(i+1)).totient := by
      rw [Nat.totient_prime_pow_succ hp]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have hv : ((p-1:ℕ):ℝ) ≤ (p^(i+1)).totient := by exact_mod_cast hu
    rwa [Nat.cast_sub hp.one_le,Nat.cast_one] at hv
  have hp0 := hp.pos
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)/(2*k))
  rw [Real.log_div (by positivity) (by positivity),le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at hu
  have hp' : 2*(k:ℝ) < p := by exact_mod_cast h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 1/2 < level k := by linarith [level_lb hk,Real.log_two_gt_d9]
  have hx := mul_lt_mul_of_pos_right hlo (sub_pos.mpr hp')
  have hy := mul_le_mul_of_nonneg_left hφ (level_pos hk).le
  have hz := mul_le_mul_of_nonneg_left hk' (level_pos hk).le
  unfold level at *
  linarith

theorem cutoff_totient (hk : 0 < k) (hd : IsPrimePow d) (hs : level k ≤ score k d) :
    d.totient ≤ k := by
  have hh : Real.log d.minFac ≤ level k := Real.log_le_log
    (by exact_mod_cast Nat.minFac_pos d) (by exact_mod_cast cutoff_base hk hd hs)
  have ht := Nat.totient_pos.mpr hd.pos
  rw [score,le_div_iff₀ (by positivity)] at hs
  have hu : (d.totient:ℝ) ≤ k := by
    apply le_of_mul_le_mul_left _ (level_pos hk)
    rw [mul_comm (level k) (k:ℝ)]
    exact hs.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  exact_mod_cast hu

theorem cutoff_power (hk : 0 < k) (hd : IsPrimePow d) (hs : level k ≤ score k d) :
    d ≤ 2*k := (twice_totient hd).trans (Nat.mul_le_mul_left _ (cutoff_totient hk hd hs))

theorem Range.mix_est (h : Range n k) (hp : Pair P Q) :
    mix n k P Q * Real.log n ≤ 4 * score k P * rate Q := by
  have hu := mul_le_mul_of_nonneg_right (h.b_est hp.left).le (rate_pos hp.right).le
  have hv := mul_le_mul_of_nonneg_right (h.b_est hp.right).le (rate_pos hp.left).le
  rw [score_eq] at hu hv ⊢
  unfold mix
  linarith

theorem Range.mix_control (h : Range n k) (hp : Pair P Q) :
    mix n k P Q ≤ score k P := by
  apply le_of_mul_le_mul_right _ h.log_pos
  refine (h.mix_est hp).trans ?_
  rw [mul_comm 4,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (score_pos h.pos hp.left).le
  linarith [h.large,level_lb h.pos,rate_le hp.right]

theorem Range.mix_size (h : Range n k) (hp : Pair P Q) (hu : level k ≤ mix n k P Q) :
    (P:ℝ)*Q*Real.log n ≤ 16*k*level k := by
  have ht := Nat.totient_pos.mpr hp.left.pos
  have ht' := Nat.totient_pos.mpr hp.right.pos
  have ha := hu.trans (h.mix_control hp)
  have hb := (hu.trans_eq (mix_comm _ _ _ _)).trans (h.mix_control hp.swap)
  have hl : Real.log P.minFac ≤ level k :=
    Real.log_le_log (by exact_mod_cast Nat.minFac_pos P) (by exact_mod_cast cutoff_base h.pos hp.left ha)
  have hr : Real.log Q.minFac ≤ level k :=
    Real.log_le_log (by exact_mod_cast Nat.minFac_pos Q) (by exact_mod_cast cutoff_base h.pos hp.right hb)
  have hx := (mul_le_mul_of_nonneg_right hu h.log_pos.le).trans (h.mix_est hp)
  rw [score,rate,← mul_div_assoc (4:ℝ),div_mul_div_comm,le_div_iff₀ (by positivity)] at hx
  have hy := mul_le_mul hl hr (Real.log_natCast_nonneg _) (level_pos h.pos).le
  have hz : (P:ℝ)*Q ≤ 4*(P.totient:ℝ)*Q.totient := by
    rw [mul_assoc]
    exact_mod_cast (Nat.totient_mul hp.coprime ▸ hp.totient_le :
      P*Q ≤ 4*(P.totient*Q.totient))
  apply le_of_mul_le_mul_left _ (level_pos h.pos)
  linarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right hz (mul_pos (level_pos h.pos) h.log_pos).le]

theorem Range.mix_four (h : Range n k) (hp : Pair P Q) (hu : level k ≤ mix n k P Q) :
    P*Q ≤ 4*k := by
  have hx : (P:ℝ)*Q ≤ 4*k := by
    apply le_of_mul_le_mul_right _ (level_pos h.pos)
    linarith [h.mix_size hp hu,mul_le_mul_of_nonneg_left h.large
      (show 0 ≤ (P:ℝ)*Q by positivity)]
  exact_mod_cast hx

end
end XII
