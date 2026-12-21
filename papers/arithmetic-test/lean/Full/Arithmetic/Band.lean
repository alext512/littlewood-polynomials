import Arithmetic.Forced

/-! Products for a common group of lengths. The band is open at its
lower end and closed at its upper end. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def primeBand (m k : ℕ) (u v : ℝ) := over m k u \ over m k v

def common (m k : ℕ) (u v : ℝ) := forced m k ∪ primeBand m k u v

variable {m k n p : ℕ} {a b u v x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem mem_primeBand : p ∈ primeBand m k u v ↔
    p ∈ full m k ∧ Large m p.minFac ∧ u < ratio m k p ∧ ratio m k p ≤ v := by
  rw [primeBand,mem_sdiff,mem_over,mem_over]
  constructor
  · rintro ⟨⟨hp,hl,h⟩,hn⟩
    exact ⟨hp,hl,h,le_of_not_gt fun h' => hn ⟨hp,hl,h'⟩⟩
  · rintro ⟨hp,hl,h,h'⟩
    exact ⟨⟨hp,hl,h⟩,fun hh => (not_lt_of_ge h') hh.2.2⟩

theorem primeBand_mass (m k : ℕ) (hu : u ≤ v) :
    mass (primeBand m k u v) = mass (over m k u) - mass (over m k v) :=
  eq_sub_of_add_eq (sum_sdiff (over_anti m k hu))

theorem common_prime (hm : Broad m) (hk : k ≤ cap m) (u v : ℝ) :
    ∀ p ∈ common m k u v, Nat.Prime p := by
  intro p hp
  rcases mem_union.mp hp with hf|hb
  · exact over_prime hm hk _ p hf
  · exact over_prime hm hk _ p (mem_sdiff.mp hb).1

theorem common_short (hm : 0 < m) (k : ℕ) (ha : a ≤ 1) (hu : a ≤ u) (v : ℝ) :
    common m k u v ⊆ short m k a := by
  intro p hp
  rcases mem_union.mp hp with hf|hb
  · exact over_short _ _ (ha.trans (topRatio_le hm)) hf
  · exact over_short _ _ hu (mem_sdiff.mp hb).1

theorem common_mass (hm : 0 < m) (k : ℕ) (hu : u ≤ v) (hv : v ≤ 1) :
    mass (common m k u v) =
    mass (forced m k) + (mass (over m k u) - mass (over m k v)) := by
  rw [← primeBand_mass _ _ hu]
  apply sum_union
  exact disjoint_left.mpr fun _ hp hb => (not_lt_of_ge
    ((mem_primeBand.mp hb).2.2.2.trans (hv.trans (topRatio_le hm)))) (mem_over.mp hp).2.2

theorem Regime.band_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a))
    (ha0 : 0 < a) (hv : 0 < v) (hu : ∀ᶠ i in atTop, A i ≤ v) :
    Tendsto (fun i => mass (primeBand (M i) (K i) (A i) v)/scale (M i)) atTop
      (𝓝 (x/a - x/v)) := by
  apply ((h.over_limit ha ha0).sub (h.over_limit tendsto_const_nhds hv)).congr'
  filter_upwards [hu] with i hi
  rw [primeBand_mass _ _ hi,sub_div]

theorem Regime.common_limit (h : Regime M K x) (ha : Tendsto A atTop (𝓝 a))
    (ha0 : 0 < a) (hv : 0 < v) (hv' : v ≤ 1) (hu : ∀ᶠ i in atTop, A i ≤ v) :
    Tendsto (fun i => mass (common (M i) (K i) (A i) v)/scale (M i)) atTop
      (𝓝 (x + (x/a - x/v))) := by
  apply (h.forced_limit.add (h.band_limit ha ha0 hv hu)).congr'
  filter_upwards [hu,h.blocks.eventually_gt_atTop 0] with i hi h0
  rw [common_mass h0 _ hi hv',primeBand_mass _ _ hi,add_div]

end
end Arithmetic
