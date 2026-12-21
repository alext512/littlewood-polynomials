import Arithmetic.Comparison

/-! The exact algebra in (70) and the equality statement of §24.
These are necessary conditions only. -/
namespace Arithmetic
open Filter
noncomputable section

def balancing (x : ℝ) := (1+Real.sqrt (1+8*x))/4

variable {x c b : ℝ} {M K : ℕ → ℕ} {R : ℕ → Bool}

theorem balancing_bounds (hx : 0 < x) (hx' : x < 1) :
    x < balancing x ∧ balancing x < 1 ∧ x/balancing x = 2*balancing x-1 ∧
    2*balancing x-1-x = 1/8-2*(balancing x-3/4)^2 := by
  have he := Real.sq_sqrt (by linarith : 0 ≤ 1+8*x)
  have hl := Real.sqrt_nonneg (1+8*x)
  have h₁ : 1 < Real.sqrt (1+8*x) := by nlinarith
  have h₂ : Real.sqrt (1+8*x) < 3 := by nlinarith
  have ha : 0 < balancing x := by unfold balancing; positivity
  have ha' : balancing x < 1 := by unfold balancing; linarith
  have hf : x = (2*balancing x-1)*balancing x := by unfold balancing; linarith only [he]
  refine ⟨?_,ha',(div_eq_iff ha.ne').mpr hf,?_⟩
  · nlinarith [mul_lt_mul_of_pos_right (show 2*balancing x-1 < 1 by linarith) ha]
  · linarith only [hf]

theorem LimitComparison.beyond (h : LimitComparison x c b) (hx : 0 < x) (hc : 0 < c) :
    balancing x < b := by
  have hb := h.lower
  have hb0 := hx.trans hb
  obtain ⟨_,_,he,_⟩ := balancing_bounds hx (hb.trans_le h.upper)
  have hu := h.trivial
  have hq : 0 < x/b+c := by positivity
  have h₁ : x/(x/b+c) < b := (div_lt_iff₀ hq).mpr (by
    linarith only [mul_div_cancel₀ x hb0.ne',mul_pos hb0 hc])
  have h₂ : x ≤ x/(x/b+c) := (le_div_iff₀ hq).mpr (mul_le_of_le_one_right hx.le hu)
  obtain ⟨a,hal,hab⟩ := exists_between h₁
  have ha := h₂.trans_lt hal
  have h₃ : x/a < x/b+c := (div_lt_iff₀ (hx.trans ha)).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hq).mp hal)
  by_contra! h'
  have h₄ := div_le_div_of_nonneg_left hx.le hb0 h'
  have h₅ : 2*a-1 < x/b+c := by linarith
  exact (not_le_of_gt (max_lt h₃ h₅)) (h.spacing a ha hab)

theorem LimitComparison.square (h : LimitComparison x c b) (hx : 0 < x) (hc : 0 < c) :
    c + (x/b-x) ≤ 1/8-2*(balancing x-3/4)^2 := by
  obtain ⟨ha,_,he,hh⟩ := balancing_bounds hx (h.lower.trans_le h.upper)
  have hf := h.spacing _ ha (h.beyond hx hc)
  rw [he,max_self] at hf
  linarith only [hf,hh]

theorem LimitComparison.critical (h : LimitComparison x (1/8) b) (hx : 0 < x) :
    x = 3/8 ∧ b = 1 := by
  have hb := hx.trans h.lower
  have hh := h.square hx (by norm_num)
  have he : x ≤ x/b := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hx.le h.upper)
  have ha : balancing x = 3/4 := by nlinarith [sq_nonneg (balancing x-3/4)]
  have heq : x/b = x := le_antisymm (by linarith [sq_nonneg (balancing x-3/4)]) he
  have ht := (balancing_bounds hx (h.lower.trans_le h.upper)).2.2.2
  rw [ha] at ht
  refine ⟨by linarith,?_⟩
  apply le_antisymm h.upper
  by_contra! h'
  have hd := div_lt_div_of_pos_left hx hb h'
  rw [div_one,heq] at hd
  exact (lt_irrefl _) hd

theorem Regime.critical (h : Regime M K x) (hc : ManyGaps M K R (1/8)) :
    x = 3/8 ∧ ∃ b : ℝ, LimitComparison x (1/8) b ∧ b = 1 := by
  obtain ⟨b,hb⟩ := h.limiting_group hc (by norm_num)
  obtain ⟨hx,he⟩ := hb.critical (h.nonzero hc (by norm_num))
  exact ⟨hx,b,hb,he⟩

end
end Arithmetic
