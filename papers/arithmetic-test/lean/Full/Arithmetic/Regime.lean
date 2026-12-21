import Arithmetic.ScaledPNT

/-! The precise prime-product estimate, with moving thresholds and
either endpoint convention, including a zero limiting order parameter. -/
namespace Arithmetic
open Filter Finset
open scoped Topology ArithmeticFunction Classical
noncomputable section

def over (m k : ℕ) (a : ℝ) :=
  (full m k).filter fun d => Large m d.minFac ∧ a < ratio m k d

def above (m k : ℕ) (a : ℝ) :=
  (full m k).filter fun d => Large m d.minFac ∧ a ≤ ratio m k d

structure Regime (M K : ℕ → ℕ) (x : ℝ) : Prop where
  blocks : Tendsto M atTop atTop
  orders : ∀ᶠ i in atTop, 0 < K i ∧ K i ≤ cap (M i)
  limit : Tendsto (fun i => intensity (M i) (K i)) atTop (𝓝 x)

variable {m k d : ℕ} {a b c x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ} {S : ℕ → Finset ℕ}

theorem mem_over :
    d ∈ over m k a ↔ d ∈ full m k ∧ Large m d.minFac ∧ a < ratio m k d := mem_filter

theorem mem_above :
    d ∈ above m k a ↔ d ∈ full m k ∧ Large m d.minFac ∧ a ≤ ratio m k d := mem_filter

theorem over_above (m k : ℕ) (a : ℝ) : over m k a ⊆ above m k a :=
  fun _ hd => mem_above.mpr ⟨(mem_over.mp hd).1,(mem_over.mp hd).2.1,(mem_over.mp hd).2.2.le⟩

theorem over_anti (m k : ℕ) (h : a ≤ b) : over m k b ⊆ over m k a :=
  fun _ hd => mem_over.mpr ⟨(mem_over.mp hd).1,(mem_over.mp hd).2.1,h.trans_lt (mem_over.mp hd).2.2⟩

theorem Regime.subseq (h : Regime M K x) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Regime (M ∘ u) (K ∘ u) x :=
  ⟨h.blocks.comp hu,hu.eventually h.orders,h.limit.comp hu⟩

theorem Regime.large (h : Regime M K x) : ∀ᶠ i in atTop, Broad (M i) :=
  h.blocks.eventually broad_eventually

theorem Regime.nonneg (h : Regime M K x) : 0 ≤ x := by
  apply ge_of_tendsto h.limit
  filter_upwards [h.blocks.eventually (eventually_ge_atTop 4),h.orders] with i hi hk
  exact (intensity_range hi hk.2).1

theorem Regime.enclose (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (hc : 0 < c) (hu : x/a < c) :
    ∀ᶠ i in atTop, above (M i) (K i) (A i) ⊆ segment (M i) c := by
  filter_upwards [h.large,h.orders,curve_upper h.blocks h.limit ha ha0 hc hu] with i hm hk htest
  intro d hd
  obtain ⟨hd,hl,hr⟩ := mem_above.mp hd
  have := hm.room.1
  exact (mem_segment (by omega) hc).mpr (htest _ (hm.large_prime hk.2 hd hl) hr).le

theorem Regime.include_segment (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (hc : 0 < c) (hl : c < x/a) :
    ∀ᶠ i in atTop, mass (segment (M i) c) ≤ baseCost (M i) + mass (over (M i) (K i) (A i)) := by
  filter_upwards [h.blocks.eventually_gt_atTop 1,h.blocks.eventually (segment_square hc),
    h.blocks.eventually (segment_size hc),curve_lower h.blocks h.limit ha ha0 hc hl,
    (eps_zero.comp h.blocks).eventually_lt ha ha0] with i hm hs hu he heps
  rw [mass_split _ (smallEnd (M i))]
  refine add_le_add (mass_small_cost (by omega) hu) ?_
  rw [← mass_filter]
  apply mass_mono
  intro d hd
  obtain ⟨hd,hp⟩ := mem_filter.mp hd
  obtain ⟨hd,hb⟩ := mem_filter.mp hd
  have hd' := pp_of_small_square (by omega) hp (hs d hd) hb
  have hr := he d hd' ((mem_segment (by omega) hc).mp hd)
  exact mem_over.mpr ⟨(mem_full hm).mpr ⟨hp,heps.le.trans hr.le⟩,
    of_not_not fun hn => (not_lt_of_ge hb) ((not_large (by omega)).mp hn),hr⟩

theorem Regime.mass_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a)
    (hs : ∀ᶠ i in atTop, over (M i) (K i) (A i) ⊆ S i ∧ S i ⊆ above (M i) (K i) (A i)) :
    Tendsto (fun i => mass (S i)/scale (M i)) atTop (𝓝 (x/a)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    by_cases h0 : l < 0
    · filter_upwards [h.blocks.eventually_gt_atTop 0] with i hi
      exact h0.trans_le (div_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        (scale_pos hi).le)
    obtain ⟨c,hlc,hc⟩ := exists_between hl
    have hc0 := (le_of_not_gt h0).trans_lt hlc
    have hh := ((segment_limit hc0).comp h.blocks).sub (baseCost_zero.comp h.blocks)
    rw [sub_zero] at hh
    filter_upwards [h.include_segment ha ha0 hc0 hc,hs,hh.eventually_const_lt hlc,
      h.blocks.eventually_gt_atTop 0] with i hi hS he hi0
    apply he.trans_le
    simp only [Function.comp_apply,← sub_div]
    exact div_le_div_of_nonneg_right ((sub_le_iff_le_add'.mpr hi).trans (mass_mono hS.1))
      (scale_pos hi0).le
  · intro u hu
    obtain ⟨c,hc,hcu⟩ := exists_between hu
    have hc0 := (div_nonneg h.nonneg ha0.le).trans_lt hc
    filter_upwards [h.enclose ha ha0 hc0 hc,hs,
      ((segment_limit hc0).comp h.blocks).eventually_lt_const hcu,
      h.blocks.eventually_gt_atTop 0] with i hi hS he hi0
    exact (div_le_div_of_nonneg_right (mass_mono (hS.2.trans hi)) (scale_pos hi0).le).trans_lt he

theorem Regime.over_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a) :
    Tendsto (fun i => mass (over (M i) (K i) (A i))/scale (M i)) atTop (𝓝 (x/a)) :=
  h.mass_limit ha ha0 (Eventually.of_forall fun _ => ⟨Subset.refl _,over_above _ _ _⟩)

theorem Regime.above_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a)) (ha0 : 0 < a) :
    Tendsto (fun i => mass (above (M i) (K i) (A i))/scale (M i)) atTop (𝓝 (x/a)) :=
  h.mass_limit ha ha0 (Eventually.of_forall fun _ => ⟨over_above _ _ _,Subset.refl _⟩)

end
end Arithmetic
