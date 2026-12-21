import Arithmetic.Leading

/-! The second projection removes the entire low tail and the common
divisor. The third additionally removes the particular missing prime. -/
namespace Arithmetic
open Filter Finset Polynomial
open scoped Topology Classical
noncomputable section

def core (m k : ℕ) (u b v : ℝ) :=
  (full m k).filter fun d => ¬ Large m d.minFac ∨ (u < ratio m k d ∧ d ∉ common m k b v)

def corePeriod (m k : ℕ) (u b v : ℝ) := (core m k u b v).lcm id

variable {m k n p d : ℕ} {a b u v x : ℝ} {M K : ℕ → ℕ} {V G : ℤ[X]}

theorem mem_core : d ∈ core m k u b v ↔ d ∈ full m k ∧
    (¬ Large m d.minFac ∨ (u < ratio m k d ∧ d ∉ common m k b v)) := mem_filter

theorem core_sub (m k : ℕ) (u b v : ℝ) : core m k u b v ⊆ full m k := filter_subset _ _

theorem core_short (m k : ℕ) (ha : a ≤ u) (b v : ℝ) :
    core m k u b v ⊆ short m k a := by
  intro d hd
  obtain ⟨hd,h⟩ := mem_core.mp hd
  exact mem_short.mpr ⟨hd,h.imp_right fun ht => ha.trans ht.1.le⟩

theorem core_heavy (m k : ℕ) (u b v : ℝ) :
    heavy m (core m k u b v) = over m k u \ common m k b v := by
  ext p
  rw [mem_heavy,mem_core,mem_sdiff,mem_over]
  tauto

theorem core_mass (hm : 0 < m) (k : ℕ) (hu : u ≤ b) (hb : b ≤ v) (hv : v ≤ 1) :
    mass (heavy m (core m k u b v)) = mass (over m k u) - mass (common m k b v) := by
  rw [core_heavy]
  apply eq_sub_of_add_eq
  apply sum_sdiff
  intro p hp
  rcases mem_union.mp hp with hf|hb'
  · exact over_anti _ _ (hu.trans (hb.trans (hv.trans (topRatio_le hm)))) hf
  · exact over_anti _ _ hu (mem_sdiff.mp hb').1

theorem corePeriod_pos (m k : ℕ) (u b v : ℝ) : 0 < corePeriod m k u b v :=
  lcm_pos fun _ hd => powers_primePow (core_sub _ _ _ _ _ hd)

theorem core_cut (hm : Broad m) (hk : k ≤ cap m) (u b v : ℝ) :
    Cut (full m k) (core m k u b v) (corePeriod m k u b v) := by
  apply cut_lcm (fun _ hd => powers_primePow hd) (core_sub _ _ _ _ _)
  intro p hp hn
  exact hm.lone hk (Subset.refl _) hp (of_not_not fun h => hn (mem_core.mpr ⟨hp,.inl h⟩))

theorem erase_cut (hm : Broad m) (hk : k ≤ cap m) (hl : Large m p.minFac)
    (u b v : ℝ) : Cut (full m k) ((core m k u b v).erase p) (((core m k u b v).erase p).lcm id) := by
  apply cut_lcm (fun _ hd => powers_primePow hd)
    ((erase_subset p _).trans (core_sub _ _ _ _ _))
  intro d hd hn
  by_cases h : d = p
  · subst d
    exact hm.lone hk (Subset.refl _) hd hl
  exact ((core_cut hm hk u b v).remove d hd fun he => hn (mem_erase.mpr ⟨h,he⟩)).1

theorem FirstMissing.core_affordable (hp : FirstMissing m k n p v) (hm : Broad m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (h : Parity n (orderPoly m k) V G) (u : ℝ) :
    Affordable k n (full m k) (core m k u (ratio m k p) v) (sizeAt m u) := by
  refine ⟨(sizeAt_pos _ _).le,?_⟩
  intro d hd hn hnd
  have := hm.room.1
  apply cost_le_sizeAt (by omega)
  apply le_of_not_gt
  intro hr
  apply hn
  refine mem_core.mpr ⟨hd,.inr ⟨hr,?_⟩⟩
  intro hh
  apply hnd
  rcases mem_union.mp hh with hf|hb
  · exact h.forced hm hk0 hk hf
  · exact hp.band_dvd hm hk d hb

theorem FirstMissing.erase_affordable (hp : FirstMissing m k n p v) (hm : Broad m)
    (hk0 : 0 < k) (hk : k ≤ cap m) (h : Parity n (orderPoly m k) V G)
    (hu : u ≤ ratio m k p) :
    Affordable k n (full m k) ((core m k u (ratio m k p) v).erase p) (Real.exp (score k p)) := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  intro d hd hn hnd
  by_cases he : d = p
  · exact le_of_eq (by rw [he])
  have := hm.room.1
  refine ((hp.core_affordable hm hk0 hk h u).2 d hd
    (fun hh => hn (mem_erase.mpr ⟨he,hh⟩)) hnd).trans ?_
  exact Real.exp_le_exp.mpr ((le_div_iff₀ (scale_pos (by omega : 0 < m))).mp hu)

end
end Arithmetic
