import Arithmetic.ShortModulus
import Arithmetic.CoreLimit

/-! Specialize the two projections to the short list and the small core.
All classes used below are made by the finite arithmetic construction. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial
open scoped Classical
noncomputable section

variable {m n J k p : ℕ} {a b d u v ρ : ℝ} {G : ℤ[X]} {r : Bool}

theorem prime_in_core (hp : FirstMissing m k n p v) (hm : Broad m) (hk0 : 0 < k)
    (hk : k ≤ cap m) (hu : eps m ≤ u) (hub : u < ratio m k p)
    (ha : Parity n (orderPoly m k) (listPoly (short m k a)) G) :
    p ∈ core m k u (ratio m k p) v := by
  have := hm.room.1
  refine mem_core.mpr ⟨hp.mem (by omega) (hu.trans hub.le),.inr ⟨hub,?_⟩⟩
  intro h
  apply hp.missing
  rcases mem_union.mp h with hf|hb
  · exact ha.forced hm hk0 hk hf
  · exact hp.band_dvd hm hk p hb

theorem direct (hm : Broad m) (hr : Regular m) (hm' : 32768 ≤ m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (ha : eps m ≤ a) (ha' : a ≤ 1)
    (hn : InBlock m n) (hn' : m^36 ≤ n) (hj : stride m k a ≤ n)
    (hf : Feasible n r (orderPoly m k) (listPoly (short m k a)) G (1-ρ))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hcost : headroom m n (stride m k a) (margin m (eps m)) ρ d)
    (hslot : 2*allowance m (sizeAt m a) ≤ ρ) : Arithmetic.Inner m n k r := by
  obtain ⟨F,hF⟩ := short_instance hm hr hm' hk0 hk ha ha' hn hn' hj hf hρ hρ' hcost
  obtain ⟨H,hH⟩ := hF.direct (short_affordable (by omega) _ _ _) hslot
  exact ⟨H,hk0,hk,hH⟩

theorem via_core (hp : FirstMissing m k n p v) (hm : Broad m) (hr : Regular m) (hm' : 32768 ≤ m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (ha : eps m ≤ a) (ha' : a ≤ 1)
    (hu : a ≤ u) (hub : u < ratio m k p)
    (hn : InBlock m n) (hn' : m^36 ≤ n) (hj : stride m k a ≤ n)
    (hf : Feasible n r (orderPoly m k) (listPoly (short m k a)) G (1-ρ))
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hcost : headroom m n (stride m k a) (margin m (eps m)) ρ d)
    (hb : Limits m n k (stride m k a) (corePeriod m k u (ratio m k p) v) p d
      (sizeAt m a) (sizeAt m u) (Real.exp (score k p))) :
    Arithmetic.Inner m n k r := by
  have ht := short_roster hm.room hk0 hk ha ha'
  obtain ⟨F,hF⟩ := make_instance hr hm' hn hn' (full_roster hm.room hk0 hk) ht
    (short_cut hm hk0 hk ha ha') (stride_pos _ _ _) hj hρ hρ' hf hcost
  have hl := core_short m k hu (ratio m k p) v
  have hL := (Finset.lcm_mono (f := id) hl).trans ht.lcm_period
  have he := (erase_subset p _).trans hl
  have hM := (Finset.lcm_mono (f := id) he).trans ht.lcm_period
  have hlarge : Large m p.minFac := by rw [hp.prime.minFac_eq]; exact hp.large
  have hc := erase_cut hm hk hlarge u (ratio m k p) v
  have hpc := prime_in_core hp hm hk0 hk (ha.trans hu) hub hf.1.1
  have hcut := core_cut hm hk u (ratio m k p) v
  have hlone := hm.lone hk (short_sub _ _ a) (hl hpc) hlarge
  obtain ⟨H,hH⟩ := hF.pair hcut hL hl hc hM he (hcut.keep p hpc)
    (hc.remove p (hcut.sub hpc) (not_mem_erase _ _)).2 hlone hp.missing
    (short_affordable (by omega) _ _ _) (hp.core_affordable hm hk0 hk hf.1.1 u)
    (hp.erase_affordable hm hk0 hk hf.1.1 hub.le) hb
  exact ⟨H,hk0,hk,hH⟩

end
end Arithmetic.ContinuousTime
