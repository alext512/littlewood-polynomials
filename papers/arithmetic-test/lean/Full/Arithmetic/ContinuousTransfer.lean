import Arithmetic.ContinuousLimits
import Arithmetic.EndpointLifting
import Arithmetic.PropositionTwo

/-! A second derivation of the complete transfer, using the product
construction, conditional resampling and the reflected integral operator. -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

variable {a b θ x η : ℝ} {M K P N H D : ℕ → ℕ} {R : ℕ → Bool}

theorem direct_transfer (hr : Regime M K x) (ha : 0 < a) (hat : a < θ)
    (hx : x/a < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, ∀ N, Transfer (M i) (K i) a θ N := by
  have hm := hr.blocks
  have ha' := hat.trans ht
  have ht0 := ha.trans hat
  filter_upwards [hr.large,hm.eventually regular_eventually,hm.eventually_ge_atTop 32768,
    (eps_zero.comp hm).eventually_lt_const ha,hr.base_budget ha ha' hx ht,
    hm.eventually (Legendre.shorter_pad ha ha' ht0),direct_slot hm hat,
    rate_room hr ha ha' hx (w:=0) (by linarith)] with i hi hreg hmi he hb hf hs hc
  rintro _ n h r rfl hn hN hd hh ⟨G,hG⟩
  have hgm := gain_bounds (by omega : 4 ≤ M i) hN hh (by omega)
  have h₀ : 0 < M i := by omega
  have h₁ := (Nat.pow_le_pow_right h₀ (by decide : 36 ≤ 100)).trans hb.site
  exact direct hi hreg hmi hG.1 hG.2.1 he.le ha'.le hN (h₁.trans hN.1) (hb.cols.trans hN.1)
    (hf _ _ _ _ hn hN hd hh G hG) hgm.1 hgm.2 (hc _ _ hN hh)
    (hs.trans (floor_le h₀ hN hh))

theorem group_transfer (hr : Regime M K x)
    (hη : 0 < η) (hη' : η < 1-x)
    (hb : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b))
    (hbv : ∀ᶠ i in atTop, ratio (M i) (K i) (P i) ≤ 1-η)
    (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, ∀ N, FirstMissing (M i) (K i) N (P i) (1-η) →
      Transfer (M i) (K i) a θ N := by
  obtain ⟨hx,hw⟩ := max_lt_iff.mp hlt
  by_cases hat : a < θ
  · exact (direct_transfer hr ha hat hx ht).mono fun _ h N _ => h N
  have hm := hr.blocks
  have ha' : a < 1 := by linarith
  have ht0 := (div_nonneg hr.nonneg ha.le).trans_lt hx
  have hv : 0 < 1-η := by linarith [hr.nonneg]
  obtain ⟨τ,γ,hτ⟩ := threshold ha (show a < b by linarith) (show x < 1-η by linarith) hv hη
  have hu := (hb.sub_const τ).eventually_const_lt hτ.kept
  filter_upwards [hr.large,hm.eventually regular_eventually,hm.eventually_ge_atTop 32768,
    (eps_zero.comp hm).eventually_lt_const ha,hr.base_budget ha ha' hx ht,
    hm.eventually (forty_six ha ha' ht0),hu,
    rate_room hr ha ha' hx (w:=a+2*η) (by linarith),
    finite_limits hr hb ha ha' hab (by linarith) hη hv hbv hτ]
    with i hi hreg hmi he hbase hf hau hc hl
  rintro _ hp n h r rfl hn hN hd hh ⟨G,hG⟩
  have hgm := gain_bounds (by omega : 4 ≤ M i) hN hh (by omega)
  have h₀ : 0 < M i := by omega
  have h₁ := (Nat.pow_le_pow_right h₀ (by decide : 36 ≤ 100)).trans hbase.site
  exact via_core hp hi hreg hmi hG.1 hG.2.1 he.le ha'.le hau.le (sub_lt_self _ hτ.tau)
    hN (h₁.trans hN.1) (hbase.cols.trans hN.1) (hf _ _ _ _ hn hN hd hh G hG)
    hgm.1 hgm.2 (hc _ _ hN hh) (hl _ hN hp)

theorem proposition_two (hr : Regime M K x) (hη : 0 < η) (hη' : η < 1-x)
    (hp : ∀ᶠ i in atTop, FirstMissing (M i) (K i) (N i) (P i) (1-η))
    (hb : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b))
    (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1)
    (hpairs : ∀ᶠ i in atTop, N i = D i + 2 * H i ∧ InBlock (M i) (D i) ∧ InBlock (M i) (N i) ∧
      stride (M i) (K i) a ∣ H i ∧ (block (M i):ℝ)^θ ≤ H i) :
    ∀ᶠ i in atTop, Outer (M i) (D i) (K i) (R i) → Arithmetic.Inner (M i) (N i) (K i) (R i) := by
  have hg := group_transfer hr hη hη' hb (hp.mono fun _ hi => hi.upper) ha hab hlt ht
  filter_upwards [hg,hp,hpairs] with i hg' hp' h
  obtain ⟨he,hn,hN,hd,hh⟩ := h
  rw [← sizeAt_eq] at hh
  exact hg' _ hp' _ _ _ he hn hN hd hh

end
end Arithmetic.ContinuousTime
