import XII.Envelope

/-! Uniform row estimates and the actual maximum. No support hypothesis on the queried order. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k s P Q : ℕ} {A : ℝ}

theorem level_half (hk : 0 < k) : 1/2 ≤ level k := by
  linarith [level_lb hk,Real.log_two_gt_d9]

theorem Mild.pure_free (h : Mild n k A) (hs : IsPrimePow s) (hb : b n k s = 0)
    (hl : Real.log s ≤ 24*level k) :
    budget n k s ≤ (300+32*A)*level k := by
  have hc : score k s ≤ Real.log n := le_of_not_gt fun hu =>
    ((b_pos h.pos h.order.le).mpr hu).ne' hb
  have hd : depth n k s ≤ 1 := (div_le_one h.log_pos).mpr hc
  have hA := h.cheb.pos
  have ht := Real.log_natCast_nonneg s
  have hh := mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 8+8*A+2*Real.log s)
  have he := mul_le_mul_of_nonneg_left (level_half h.pos) hA.le
  have hv := h.total_pp h.cheb hs
  rw [budget,raised_pp hs,pureCount,hb,if_pos rfl]
  split_ifs with hu
  · rw [Nat.cast_one]
    linarith [level_half h.pos,overhead_one]
  rw [Nat.cast_zero,overhead_zero]
  linarith [level_half h.pos]

theorem Mild.pure_forced (h : Mild n k A) (hs : IsPrimePow s) (hb : 0 < b n k s)
    (hl : Real.log s ≤ 24*level k) :
    budget n k s ≤ (300+32*A)*level k := by
  have hu : (b n k s:ℝ) ≤ 2*ratioK n k :=
    (h.b_depth hs).trans (mul_le_mul_of_nonneg_left (h.depth_le hs) (by norm_num))
  have hv : (b n k s:ℝ)*Real.log s ≤ 32*ratioK n k := by
    linarith [h.depth_log hs,h.depth_pos hs,mul_le_mul_of_nonneg_right
      (h.b_depth hs) (Real.log_natCast_nonneg s)]
  have he := overhead_le (by omega : 0 < b n k s + 2)
  rw [show b n k s + 2 - 1 = b n k s + 1 by omega,Nat.cast_add,Nat.cast_ofNat] at he
  rw [budget,raised_pp hs,pureCount,if_pos (h.forced_listed hb),if_neg hb.ne',
    Nat.cast_add,Nat.cast_ofNat]
  linarith [h.total_rough h.cheb hs,h.maximal hs,h.small,h.ratio_pos,level_half h.pos,
    mul_pos h.cheb.pos (level_pos h.pos)]

theorem Mild.pair_budget (h : Mild n k A) (hp : Pair P Q)
    (hl : Real.log (P*Q:ℕ) ≤ 24*level k) :
    budget n k (P*Q) ≤ (300+32*A)*level k := by
  have ht := h.total_mix hp
  have ha := mul_pos h.cheb.pos (level_pos h.pos)
  rw [budget,raised_of_ne hp.ne,hp.copies_eq]
  split_ifs with hu
  · rw [Nat.cast_one]
    linarith [h.mix_small hp,h.ratio_small,overhead_one,level_half h.pos]
  rw [Nat.cast_zero,overhead_zero]
  linarith [level_half h.pos]

theorem Mild.budget_bound (h : Mild n k A) (hs : s ∈ Icc 1 (lengthD n k)) :
    budget n k s ≤ (300+32*A)*level k := by
  obtain ⟨hs,hd⟩ := mem_Icc.mp hs
  have hl := (Real.log_le_log (by exact_mod_cast hs : (0:ℝ)<s)
    (by exact_mod_cast hd : (s:ℝ) ≤ lengthD n k)).trans h.log_D
  have hA := h.cheb.pos
  have he := level_pos h.pos
  by_cases e : s = 1
  · subst s; exact h.identity.trans (by positivity)
  by_cases hp : IsPrimePow s
  · rcases Nat.eq_zero_or_pos (b n k s) with hb|hb
    · exact h.pure_free hp hb hl
    exact h.pure_forced hp hb hl
  by_cases hu : ∃ P Q, Pair P Q ∧ s = P*Q
  · obtain ⟨P,Q,hh,rfl⟩ := hu
    exact h.pair_budget hh hl
  have hm : ¬Mixed n k s := by
    rintro ⟨P,Q,hh,hq,_⟩
    exact hu ⟨_,_,hh,hq⟩
  rw [budget,raised_of_ne e,copies,if_neg e,if_neg hp,if_neg hm,Nat.cast_zero,overhead_zero]
  linarith [total_many n k hs e hp hu,mul_pos hA he]

theorem Mild.amp_log (h : Mild n k A) :
    Real.log (F167.amplitude (raised n k) n (lengthD n k)) ≤ (300+32*A)*level k := by
  have hu := F167.one_amp (raised n k) n (lengthD n k)
  rw [Real.log_le_iff_le_exp (by linarith),F167.amplitude_spec]
  refine ⟨Real.one_le_exp_iff.mpr (by have := h.cheb.pos; have := level_pos h.pos; positivity),?_⟩
  intro s hs
  have hp := (mem_Icc.mp hs).1
  rw [← Real.log_le_iff_le_exp (price_pos h.npos _ _ hp)]
  exact (h.log_price _ hp).trans (h.budget_bound hs)

def pricePower (A : ℝ) := ⌈300+32*A⌉₊

theorem Mild.amp_le (h : Mild n k A) :
    F167.amplitude (raised n k) n (lengthD n k) ≤ (2*(k:ℝ))^pricePower A := by
  have hk := h.pos
  have hu := F167.one_amp (raised n k) n (lengthD n k)
  rw [← Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow]
  exact h.amp_log.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (level_pos hk).le)

end
end XII
