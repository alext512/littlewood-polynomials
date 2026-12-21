import Arithmetic.Interval

/-! Proposition 1 directly from the original unshortened period.
Use the affine upper envelope min(7/8,x+1/4) in (40). -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

variable {a c x : ℝ} {M K : ℕ → ℕ} {R : ℕ → Bool}

theorem Regime.ordinary_exponent (h : Regime M K x) (hc : ManyGaps M K R c)
    (ha : 1/8 ≤ a) (ha' : a ≤ 7/8) : x+c ≤ max (x/a) a := by
  have hm := h.blocks
  have hj := growth_log hm
    (Eventually.of_forall fun _ => by exact_mod_cast ordinary_pos _ _ _)
    (h.ordinary_limit tendsto_const_nhds (show 0 < a by linarith) (by linarith))
  have hl := above_log hm ((hm.eventually (eventually_ge_atTop 2)).mono
    fun _ hi => by exact_mod_cast mandatory_pos hi _) h.mandatory_limit
  have he := ((eps_zero.comp hm).const_mul 2).const_add a
  rw [mul_zero,add_zero] at he
  have hsum := hj.add_max (growth_vary M he) hm
  refine (hl.mul hc).compare (hsum.const_mul hm (by norm_num : (0:ℝ) ≤ 2)) hm ?_
  filter_upwards [hm.eventually ordinary_count] with i hi
  exact hi _ _ _ ha ha'

theorem Regime.quarter (h : Regime M K x) (hc : ManyGaps M K R c) : c ≤ 1/4 := by
  have hx := h.nonneg
  have ht := h.forced_exponent hc
  by_cases hu : 3/4 ≤ x
  · linarith
  let a := min (7/8) (x+1/4)
  have ha : 1/8 ≤ a := le_min (by norm_num) (by linarith)
  have hh := h.ordinary_exponent hc ha (min_le_left _ _)
  have he : x/a ≤ x+1/4 := by
    apply (div_le_iff₀ (by linarith : 0 < a)).mpr
    unfold a
    rcases le_total (7/8) (x+1/4) with h1|h1
    · rw [min_eq_left h1]
      linarith
    · rw [min_eq_right h1]
      linarith [sq_nonneg (x-1/4)]
  have he' := hh.trans (max_le he (min_le_right _ _))
  linarith

theorem per_request_quarter : PerRequest (1/4) := by
  by_contra h
  obtain ⟨c,hc,M,K,R,x,hr,he⟩ := counter_regime h
  exact (not_le_of_gt hc) (hr.quarter he)

theorem proposition_one : ByBlock exceptions (1/4) ∧ UpTo through (1/4) := by
  have h := per_request_quarter.simultaneous
  exact ⟨h,through_le h (by norm_num)⟩

end
end Arithmetic
