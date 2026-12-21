import Arithmetic.EndpointGram
import Arithmetic.ShortClosure

/-! The Legendre proof of (35) and (46). The polynomial endpoint estimate
is uniform over all separating functionals and all eligible lists. -/
namespace Arithmetic.Legendre
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {m k b n : ℕ} {a θ : ℝ} {s : Finset ℕ} {r : Bool} {G : ℤ[X]}

theorem legendre_pad (hm : Regular m) (hm' : 32768 ≤ m)
    (hs : Roster m k s) (hn : InBlock m n) (hN : InBlock m (n+2*b))
    (hd : period m k s ∣ b) (hb : m^36 ≤ b)
    (h : Feasible n r (orderPoly m k) (listPoly s) G 1) :
    Feasible (n+2*b) r (orderPoly m k) (listPoly s)
      (X^b*G) (1-marginGain m (n+2*b) b) := by
  obtain ⟨ha,u,hu,hw⟩ := h
  have hm₀ : 0 < m := by omega
  have hb₀ := (pow_pos hm₀ _).trans_le hb
  have hK : 0 < (↑(m^14:ℕ) * condition (m^14)) := by unfold condition; positivity
  have he := legendre_edge hm hm' hs hb
    (show b ≤ Margin.width n b by unfold Margin.width; omega)
  have hc : 1 ≤ (m:ℝ)^80 := one_le_pow₀ (by exact_mod_cast hm₀)
  have hr := sub_nonneg.mpr (div_le_self (Margin.rho_pos (Margin.width_pos n hb₀) hb₀).le hc
    |>.trans (Margin.rho_le n hb₀))
  obtain ⟨v,hv,hv'⟩ := Margin.Readback.contracted (family_closed _ _ _) hb₀ hu (hs.low hw) hK
    he (edge_cost hs.room.1 hN) (Dual.raw _ _ _ hr)
  have ho : Feasible (n+2*b) r (orderPoly m k) (listPoly s) (X^b*G) (1-loss m (n+2*b) b) :=
    ⟨hs.admissible_shift hn ha hd,v,hv,hs.shift hw hv'⟩
  exact ho.mono (sub_le_sub_left (gain_le_loss (by omega) hN.pos b) 1)

theorem shorter_pad (ha : 0 < a) (ha' : a < 1) (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, ∀ n k h r, InBlock m n → InBlock m (n+2*h) →
      stride m k a ∣ h → sizeAt m θ ≤ h → ∀ G, Success m n k r (eps m) 1 G →
      Feasible (n+2*h) r (orderPoly m k) (listPoly (short m k a))
        (X^h*G) (1-marginGain m (n+2*h) h) := by
  filter_upwards [regular_eventually,eventually_ge_atTop 32768,eps_zero.eventually_lt_const ha,
    poly_le_block_pow 36 hθ] with m hm hm' he hp
  intro n k h r hn hN hd hh G hG
  rw [sizeAt_eq] at hh
  have hs := short_roster hm.room hG.1 hG.2.1 he.le ha'.le
  exact legendre_pad hm hm' hs hn hN hd (by exact_mod_cast hp.trans hh)
    (hG.2.2.restrict (short_sub _ _ _))

end
end Arithmetic.Legendre
