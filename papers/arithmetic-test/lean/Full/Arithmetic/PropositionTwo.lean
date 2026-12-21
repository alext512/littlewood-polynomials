import Arithmetic.Numeric

/-! Proposition 2, both as an eventual implication for the whole group
and in the single-pair formulation of (45), (56). -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {a b θ x η : ℝ} {M K P N H D : ℕ → ℕ} {R : ℕ → Bool}

theorem Regime.group_transfer (hr : Regime M K x)
    (hη : 0 < η) (hη' : η < 1-x)
    (hb : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b))
    (hbv : ∀ᶠ i in atTop, ratio (M i) (K i) (P i) ≤ 1-η)
    (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, ∀ N, FirstMissing (M i) (K i) N (P i) (1-η) →
      Transfer (M i) (K i) a θ N := by
  obtain ⟨hx,hs⟩ := max_lt_iff.mp hlt
  by_cases hat : a < θ
  · filter_upwards [hr.direct ha hat hx ht] with i hi
    exact fun N _ => hi N
  have ha' : a < 1 := by linarith
  have hv : 0 < 1-η := by linarith [hr.nonneg]
  obtain ⟨u,hau,hub,hl⟩ := core_threshold ha (show a < b by linarith)
    (show x < 1-η by linarith) hv (by linarith)
  have hc := hr.blur_budget hb ha ha' hx ht (w := a+2*η) (by linarith)
    (by linarith) (by linarith) (ha.trans hau) hub hv (by linarith) hbv hl (by linarith)
  filter_upwards [hr.large,hr.orders,(eps_zero.comp hr.blocks).eventually_lt_const ha,
    hb.eventually_const_lt hub,hc] with i hm hk h0 hu hc'
  rintro _ hp n h r rfl hn hN hd hh ho
  have := hm.room.1
  have hmi : 0 < M i := by omega
  obtain ⟨G,hG⟩ := ho.padded hm.room h0.le ha'.le hn hN hd (hc'.base.step hh)
  have hg := grid_of_le (stride_pos _ _ _) (hc'.base.cols.trans hN.1)
  have hρ := loss_bounds hmi (by omega : h ≤ n+2*h)
  obtain ⟨B,hB⟩ := hc'.pair hg hN hmi hh
  rw [cost_ratio hmi] at hB
  exact hp.padded_variation hm hk.1 hk.2 h0.le ha'.le hau.le hu.le hN
    (hc'.base.site.trans hN.1) hg hG hρ.1 hρ.2 hc'.base.margin hB

theorem proposition_two (hr : Regime M K x) (hη : 0 < η) (hη' : η < 1-x)
    (hp : ∀ᶠ i in atTop, FirstMissing (M i) (K i) (N i) (P i) (1-η))
    (hb : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b))
    (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1)
    (hpairs : ∀ᶠ i in atTop, N i = D i + 2 * H i ∧ InBlock (M i) (D i) ∧ InBlock (M i) (N i) ∧
      stride (M i) (K i) a ∣ H i ∧ (block (M i):ℝ)^θ ≤ H i) :
    ∀ᶠ i in atTop, Outer (M i) (D i) (K i) (R i) → Inner (M i) (N i) (K i) (R i) := by
  have hg := hr.group_transfer hη hη' hb (hp.mono fun _ hi => hi.upper) ha hab hlt ht
  filter_upwards [hg,hp,hpairs] with i hg' hp' h
  obtain ⟨he,hn,hN,hd,hh⟩ := h
  rw [← sizeAt_eq] at hh
  exact hg' _ hp' _ _ _ he hn hN hd hh

end
end Arithmetic
