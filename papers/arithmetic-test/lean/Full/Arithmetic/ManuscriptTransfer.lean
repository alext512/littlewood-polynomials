import Arithmetic.ActiveVariation
import Arithmetic.ContinuousTransfer

/-! Proposition 2 following the single-prime tests and the tail
telescoping argument, with the hypotheses of (45) and (56). -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

variable {a b θ x η : ℝ} {M K P N H D : ℕ → ℕ} {R : ℕ → Bool}

theorem PrimeLimits.smaller {m n J L k p : ℕ} {a η τ γ : ℝ}
    (h : PrimeLimits m n k J p a η τ γ) (hl : L ≤ J) :
    PrimeLimits m n k L p a η τ γ := by
  refine ⟨?_,h.slot,h.factor,h.tau,h.kept,h.cap,h.tail,h.decay,h.tiny,h.need,h.gain⟩
  exact ⟨h.base.cost,h.base.positive,h.base.small,(smaller_grid hl _ _).trans h.base.grid,
    h.base.step,h.base.tail,h.base.pair,h.base.smooth⟩

theorem manuscript_group (hr : Regime M K x)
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
  filter_upwards [hr.large,hm.eventually regular_eventually,hm.eventually_ge_atTop 32768,
    (eps_zero.comp hm).eventually_lt_const ha,hr.base_budget ha ha' hx ht,
    hm.eventually (Legendre.shorter_pad ha ha' ht0),rate_room hr ha ha' hx (w:=a+2*η) (by linarith),
    prime_limits hr hb ha ha' hab (by linarith) hη hv hbv hτ]
    with i hi hreg hmi he hbase hf hc hl
  rintro _ hp n h r rfl hn hN hd hh ⟨G,hG⟩
  have hgm := gain_bounds (by omega : 4 ≤ M i) hN hh (by omega)
  have h₀ : 0 < M i := by omega
  have h₁ := (Nat.pow_le_pow_right h₀ (by decide : 36 ≤ 100)).trans hbase.site
  have ht' := short_roster hi.room hG.1 hG.2.1 he.le ha'.le
  obtain ⟨F,hF⟩ := short_instance hi hreg hmi hG.1 hG.2.1 he.le ha'.le hN (h₁.trans hN.1)
    (hbase.cols.trans hN.1) (hf _ _ _ _ hn hN hd hh G hG) hgm.1 hgm.2 (hc _ _ hN hh)
  obtain ⟨L,hL⟩ := active_restore hF hi he.le hp ((hl _ hN hp).smaller (short_modulus_le ht'))
  exact ⟨L,hG.1,hG.2.1,hL⟩

theorem manuscript_transfer (hr : Regime M K x) (hη : 0 < η) (hη' : η < 1-x)
    (hp : ∀ᶠ i in atTop, FirstMissing (M i) (K i) (N i) (P i) (1-η))
    (hb : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b))
    (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1)
    (hpairs : ∀ᶠ i in atTop, N i = D i + 2 * H i ∧ InBlock (M i) (D i) ∧ InBlock (M i) (N i) ∧
      stride (M i) (K i) a ∣ H i ∧ (block (M i):ℝ)^θ ≤ H i) :
    ∀ᶠ i in atTop, Outer (M i) (D i) (K i) (R i) → Arithmetic.Inner (M i) (N i) (K i) (R i) := by
  have hg := manuscript_group hr hη hη' hb (hp.mono fun _ hi => hi.upper) ha hab hlt ht
  filter_upwards [hg,hp,hpairs] with i hg' hp' h
  obtain ⟨he,hn,hN,hd,hh⟩ := h
  rw [← sizeAt_eq] at hh
  exact hg' _ hp' _ _ _ he hn hN hd hh

end
end Arithmetic.ContinuousTime
