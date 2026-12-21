import Arithmetic.ContinuousSavings

/-! All requirements for the pair criterion hold at once, uniformly in
the length and the flag. The smoothing radius is exactly X^(a+2η−1). -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

variable {x a b η γ τ : ℝ} {M K P : ℕ → ℕ}

theorem finite_limits (hr : Regime M K x) (hb : Tendsto (fun i => ratio (M i) (K i) (P i))
    atTop (𝓝 b)) (ha : 0 < a) (ha' : a < 1) (hab : a < b-3*η)
    (hx : x/a < b) (hη : 0 < η) (hv : 0 < 1-η)
    (hbv : ∀ᶠ i in atTop, ratio (M i) (K i) (P i) ≤ 1-η) (h : Threshold x a b η τ γ) :
    ∀ᶠ i in atTop, ∀ n, InBlock (M i) n → FirstMissing (M i) (K i) n (P i) (1-η) →
      Limits (M i) n (K i) (stride (M i) (K i) a)
        (corePeriod (M i) (K i) (ratio (M i) (K i) (P i) - τ) (ratio (M i) (K i) (P i)) (1-η))
        (P i) (sizeAt (M i) (a+2*η-1)) (sizeAt (M i) a)
        (sizeAt (M i) (ratio (M i) (K i) (P i) - τ)) (Real.exp (score (K i) (P i))) := by
  have hm := hr.blocks
  have hb' := le_of_tendsto hb hbv
  have h₀ := (vanish_rate (by linarith : a+2*η-1 < 0)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have h₁ := ((growth_grid hr ha ha').const_mul hm (by norm_num : (0:ℝ) ≤ 4)).le
    (above_vary M (hb.sub_const 1)) (by linarith)
  have h₂ := ((growth_size M (a+2*η-1)).const_mul hm (by norm_num : (0:ℝ) ≤ 32)).le
    (above_vary M (hb.sub_const 1)) (by linarith)
  have h₃ := sixty hr hb ha hη hv hbv h
  have h₄ := (vanish_rate (neg_neg_of_pos h.gamma)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hr.large,hr.orders,hm.eventually cost_bound,hm.eventually h₀,
    h₁,h₂,h₃,hm.eventually h₄,hm.eventually (pair_decay h.gamma),
    hm.eventually (tail_step h.gamma),hm.eventually (correction_slot h.gamma),
    hm.eventually (smooth_saving h.gamma),hm.eventually (correction_slot hη),
    (eps_zero.comp hm).eventually_lt_const ha,hb.eventually_const_lt (show a < b by linarith)]
    with i hi hk hc h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 he haB
  intro n hn hp
  have hmi := hi.room.1
  have hmi' : 0 < M i := by omega
  let B := ratio (M i) (K i) (P i)
  have hmem := hp.mem (by omega) (he.le.trans haB.le)
  have hle := extra_le hi.room.1 hi.room.2.1 hk.2 ((full_roster hi.room hk.1 hk.2).sub hmem)
  have hh := h6 B τ h.range
  refine ⟨hc,sizeAt_pos _ _,h0,(grid_mono _ _ hn).trans ?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact h1
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact h2
  · exact (h7 (B-τ)).trans (by linarith only [hh.1,hh.2])
  · rw [← cost_ratio hmi']
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h7 B) (by norm_num : (0:ℝ) ≤ 4)) (by positivity)).trans ?_
    exact (h5 _ _ _ _ h3 hle hp.upper).trans h4.le
  · have h₅ := h8 _ a _ (corePeriod_pos _ _ _ _ _) h3
    rw [show a+η-1 = a-1+η by ring] at h₅
    exact (h9 a).trans h₅

end
end Arithmetic.ContinuousTime
