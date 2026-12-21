import Arithmetic.CoreLimit

/-! Restore the full test from the padded, shorter test in (45)–(46).
The congruence and parity conditions at the longer length are consequences
of the outer test at the earlier length. -/
namespace Arithmetic
open Finset Polynomial
open scoped Classical
noncomputable section

variable {m k n p T B h : ℕ} {a u v ρ : ℝ} {G : ℤ[X]} {r : Bool}

theorem Feasible.restrict {s t : Finset ℕ} {c : ℝ}
    (h : Feasible n r (orderPoly m k) (listPoly s) G c) (ht : t ⊆ s) :
    Feasible n r (orderPoly m k) (listPoly t) G c := by
  obtain ⟨ha,w,hw,he⟩ := h
  exact ⟨ha.restrict ht,w,hw,he.restrict ht⟩

theorem Outer.padded (ho : Outer m n k r) (hm : Room m) (ha : eps m ≤ a) (ha' : a ≤ 1)
    (hn : InBlock m n) (hN : InBlock m (n+2*h)) (hd : stride m k a ∣ h) (hh : m^100 ≤ h) :
    ∃ G, Feasible (n+2*h) r (orderPoly m k) (listPoly (short m k a)) G
      (1-loss m (n+2*h) h) := by
  obtain ⟨G,hk0,hk,hg⟩ := ho
  exact ⟨_,(short_roster hm hk0 hk ha ha').interval hn hN hd hh (hg.restrict (short_sub _ _ _))⟩

theorem padded_direct (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m) (ha : eps m ≤ a)
    (ha' : a ≤ 1) (hn : InBlock m n) (hn' : m^100 ≤ n) (hg : Grid n T (stride m k a))
    (hf : Feasible n r (orderPoly m k) (listPoly (short m k a)) G (1-ρ))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : margin m (eps m) ≤ 1)
    (hs : reserve m (sizeAt m a) ≤ (T:ℝ)*stride m k a*ρ)
    (hb : margin m (eps m)*n + 2*(m:ℝ)^290*stride m k a ≤ ρ*n/2) :
    Inner m n k r := by
  have := hm.room.1
  obtain ⟨H,hH⟩ := (short_cut hm hk0 hk ha ha').direct (full_roster hm.room hk0 hk)
    hn hn' hg hf (short_affordable (by omega) _ _ _) hρ hρ' hδ hs hb
  exact ⟨H,hk0,hk,hH⟩

theorem FirstMissing.padded_variation (hp : FirstMissing m k n p v)
    (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m) (ha : eps m ≤ a) (ha' : a ≤ 1)
    (hu : a ≤ u) (hub : u ≤ ratio m k p)
    (hn : InBlock m n) (hn' : m^100 ≤ n) (hg : Grid n T (stride m k a))
    (hf : Feasible n r (orderPoly m k) (listPoly (short m k a)) G (1-ρ))
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : margin m (eps m) ≤ 1)
    (hb : PairBudget m n T (stride m k a) (corePeriod m k u (ratio m k p) v) B
      (margin m (eps m)) ρ (sizeAt m a) (sizeAt m u) (Real.exp (score k p)) (Real.exp (score k p))) :
    Inner m n k r := by
  have := hm.room.1
  have ht := short_roster hm.room hk0 hk ha ha'
  have hl := core_short m k hu (ratio m k p) v
  have hL := (Finset.lcm_mono (f := id) hl).trans ht.lcm_period
  have he := (erase_subset p _).trans hl
  have hM := (Finset.lcm_mono (f := id) he).trans ht.lcm_period
  have hlarge : Large m p.minFac := by rw [hp.prime.minFac_eq]; exact hp.large
  have hc := erase_cut hm hk hlarge u (ratio m k p) v
  have hmem := hp.mem (by omega) (ha.trans (hu.trans hub))
  have hlone := hm.lone hk (short_sub _ _ a)
    (mem_short.mpr ⟨hmem,.inr (hu.trans hub)⟩) hlarge
  obtain ⟨H,hH⟩ := (short_cut hm hk0 hk ha ha').variation (full_roster hm.room hk0 hk) ht
    hn hn' hg (core_cut hm hk u (ratio m k p) v) hL hl hc hM he hlone hp.missing
    (hc.remove p hmem (not_mem_erase _ _)).2 hf (short_affordable (by omega) _ _ _)
    (hp.core_affordable hm hk0 hk hf.1.1 u) (hp.erase_affordable hm hk0 hk hf.1.1 hub)
    hρ hρ' hδ hb
  exact ⟨H,hk0,hk,hH⟩

end
end Arithmetic
