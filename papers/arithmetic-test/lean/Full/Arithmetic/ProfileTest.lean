import Arithmetic.ProfileNorm
import Arithmetic.Drop
import Arithmetic.ErrorBudget

/-! The exact observation in §20, uniformly for all legal projections. -/
namespace Arithmetic.ContinuousTime
open Filter Finset Polynomial Legendre Asymptotics
open scoped Topology
noncomputable section

variable {a x θ : ℝ} {M K N H : ℕ → ℕ} {e : ℕ → ℝ}

def Observation (m n h k : ℕ) (a E : ℝ) : Prop :=
  ∀ J, Drop m k a J → ∀ r G F g,
    let s := full m k
    let t := retainedFor m k J
    let R := missing n s t
    Bounded J F (1-marginGain m n h) →
    Admissible n r (orderPoly m k) (listPoly t) G →
    Approximation m n k J t G F E →
    (∀ p ∈ R, LocalChoice m n k p r (g p)) →
    Residues.Centered R g →
    (∑ p ∈ R, supNorm p (g p)) ≤ slack J F/2 →
    Arithmetic.Inner m n k r ∧
      ∃ B, Feasible n r (orderPoly m k) (listPoly s) B (1-margin m (eps m)) ∧
        listPoly t ∣ G - B ∧ Matches m n k s t B g

theorem uniform_observation (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (ht : θ < 1) :
    ∀ᶠ i in atTop, ∀ n h E, InBlock (M i) n → h ≤ n → sizeAt (M i) θ ≤ (h:ℕ) →
      E ≤ tolerance * (marginGain (M i) n h * scale (M i)^(-(10:ℝ))) →
        Observation (M i) n h (K i) a E := by
  filter_upwards [hr.large,hr.orders,hr.blocks.eventually_ge_atTop 32768,
    hr.blocks.eventually regular_eventually,hr.blocks.eventually (poly_le_block 36),
    (eps_zero.comp hr.blocks).eventually_lt_const ha,hr.base_budget ha ha' hx ht,
    full_cost_small hr ha ha' hx] with i hi hk hm hreg hn' he hb hc
  intro n h E hn hle hh hE J hJ r G F g
  dsimp only
  intro hF hG hf hg h0 hslot
  have hs := short_roster hi.room hk.1 hk.2 he.le ha'.le
  have hl := hJ.le hs
  obtain ⟨hl₁,hl₂⟩ := gain_bounds (by omega : 4 ≤ M i) hn hh hle
  obtain ⟨B,hB⟩ := from_local_profiles hreg hm hn (hn'.trans hn.1)
    (full_roster hi.room hk.1 hk.2) (hJ.cut hi hk.2) hJ.pos (hl.trans (hb.cols.trans hn.1))
    hl₁ hl₂ hF hG hf (hf.nonneg hk.1) hg h0 hslot (hc _ _ _ _ _ hn hh hl hE)
  exact ⟨⟨B,hk.1,hk.2,hB.1⟩,B,hB⟩

theorem asymptotic_observation (hr : Regime M K x) (ha : 0 < a) (ha' : a < 1)
    (hx : x/a < θ) (ht : θ < 1)
    (hn : ∀ᶠ i in atTop, InBlock (M i) (N i) ∧ H i ≤ N i ∧ sizeAt (M i) θ ≤ H i)
    (he : e =o[atTop] (fun i => marginGain (M i) (N i) (H i) * scale (M i)^(-(10:ℝ)))) :
    ∀ᶠ i in atTop, Observation (M i) (N i) (H i) (K i) a (e i) := by
  filter_upwards [uniform_observation hr ha ha' hx ht,hn,eventually_tolerated hr.blocks he]
    with i hi hh hE
  exact hi _ _ _ hh.1 hh.2.1 hh.2.2 hE

end
end Arithmetic.ContinuousTime
