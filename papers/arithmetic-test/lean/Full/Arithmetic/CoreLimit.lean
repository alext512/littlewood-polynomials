import Arithmetic.Core

/-! Logarithmic cost of the coarser period after the common factors
have been removed. The value in (60) will be strictly below η. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

variable {m k : ℕ} {a b u v x : ℝ} {M K : ℕ → ℕ} {s : Finset ℕ}
    {S : ℕ → Finset ℕ} {A : ℕ → ℝ}

theorem lcm_log_lower (hm : Broad m) (hk : k ≤ cap m) (hs : s ⊆ full m k) :
    mass (heavy m s) ≤ Real.log (↑(s.lcm id:ℕ):ℝ) := by
  have hp := heavy_prime hm hk hs
  have he := primeProduct_dvd hp
    (fun _ hd => Finset.dvd_lcm (s := s) (f := id) (mem_heavy.mp hd).1)
  have hl := lcm_pos (s := s) (fun _ hd => powers_primePow (hs hd))
  rw [← primeProduct_log hp]
  exact Real.log_le_log (by exact_mod_cast primeProduct_pos hp)
    (by exact_mod_cast Nat.le_of_dvd hl he)

theorem Regime.lcm_limit (h : Regime M K x)
    (hs : ∀ᶠ i in atTop, S i ⊆ full (M i) (K i))
    (ha : Tendsto (fun i => mass (heavy (M i) (S i)) / scale (M i)) atTop (𝓝 a)) :
    Tendsto (fun i => Real.log (↑((S i).lcm id:ℕ):ℝ)/scale (M i)) atTop (𝓝 a) := by
  have hu := (baseCost_zero.comp h.blocks).add ha
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hu ?_ ?_
  · filter_upwards [h.large,h.orders,hs,h.blocks.eventually_gt_atTop 0] with i hm hk hh hi
    exact div_le_div_of_nonneg_right (lcm_log_lower hm hk.2 hh) (scale_pos hi).le
  · filter_upwards [h.large,h.orders,hs,h.blocks.eventually_gt_atTop 0] with i hm hk hh hi
    simp only [Function.comp_apply,← add_div]
    exact div_le_div_of_nonneg_right (lcm_log_upper hm hk.2 hh) (scale_pos hi).le

theorem Regime.core_limit (h : Regime M K x) (hb : Tendsto A atTop (𝓝 b))
    (hu : 0 < u) (hub : u < b) (hv : 0 < v) (hv' : v ≤ 1) (hbv : ∀ᶠ i in atTop, A i ≤ v) :
    Tendsto (fun i => Real.log (corePeriod (M i) (K i) u (A i) v)/scale (M i)) atTop
      (𝓝 (x/u - (x + (x/b - x/v)))) := by
  apply h.lcm_limit (Eventually.of_forall fun _ => core_sub _ _ _ _ _)
  have hc := h.common_limit hb (hu.trans hub) hv hv' hbv
  apply ((h.over_limit tendsto_const_nhds hu).sub hc).congr'
  filter_upwards [hbv,hb.eventually_const_lt hub,h.blocks.eventually_gt_atTop 0] with i hi h0 hm
  rw [core_mass hm _ h0.le hi hv',sub_div]

end
end Arithmetic
