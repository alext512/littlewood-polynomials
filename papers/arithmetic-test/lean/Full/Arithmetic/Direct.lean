import Arithmetic.BaseBudget

/-! The direct transfer needs only θ > a and θ > x/a. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

def Transfer (m k : ℕ) (a θ : ℝ) (N : ℕ) : Prop :=
  ∀ (n h : ℕ) (r : Bool), N = n+2*h → InBlock m n → InBlock m N →
    stride m k a ∣ h → sizeAt m θ ≤ h → Outer m n k r → Inner m N k r

variable {a θ x : ℝ} {M K : ℕ → ℕ}

theorem Regime.direct (hr : Regime M K x) (ha : 0 < a) (hat : a < θ)
    (hx : x/a < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, ∀ N, Transfer (M i) (K i) a θ N := by
  have ha' := hat.trans ht
  have hres := ((growth_size M a).reserve hr.blocks).polynomial hr.blocks 80
  have hres' := hres.const_mul hr.blocks (by norm_num : (0:ℝ) ≤ 2)
  filter_upwards [hr.large,hr.orders,(eps_zero.comp hr.blocks).eventually_lt_const ha,
    hr.base_budget ha ha' hx ht,hres'.bound _ hat] with i hm hk h0 hb he
  rw [← mul_assoc] at he
  rintro _ n h r rfl hn hN hd hh ho
  have := hm.room.1
  have hmi : 0 < M i := by omega
  obtain ⟨G,hG⟩ := ho.padded hm.room h0.le ha'.le hn hN hd (hb.step hh)
  have hg := grid_of_le (stride_pos _ _ _) (hb.cols.trans hN.1)
  have hl := loss_bounds hmi (by omega : h ≤ n+2*h)
  have hc := hb.cost_bound hmi hN hh
  exact padded_direct hm hk.1 hk.2 h0.le ha'.le hN (hb.site.trans hN.1) hg hG hl.1 hl.2
    hb.margin (hg.direct_slack hmi hN.pos hh he) (by
      linarith only [hc,mul_nonneg hl.1 (Nat.cast_nonneg (α := ℝ) (n+2*h))])

end
end Arithmetic
