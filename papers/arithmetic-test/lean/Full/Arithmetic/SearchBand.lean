import Arithmetic.OddPrimes
import Arithmetic.CapLimit
import Arithmetic.Leading

/-! The auxiliary interval [M²,2M²] in §23, with M = log X. -/
namespace Arithmetic
open Filter Finset PrimeWeight
open scoped Topology Classical
noncomputable section

def searchBand (m : ℕ) :=
  (throughReal (2*scale m^2)).filter fun p : ℕ => p.Prime ∧ scale m^2 ≤ p

theorem mem_search {m p : ℕ} : p ∈ searchBand m ↔
    p.Prime ∧ scale m^2 ≤ p ∧ (p:ℝ) ≤ 2*scale m^2 := by
  rw [searchBand,mem_filter,mem_through (by positivity)]
  tauto

theorem search_mass (m : ℕ) :
    mass (bases (2*scale m^2)) - mass (bases (scale m^2)) ≤ mass (searchBand m) := by
  have hh : bases (scale m^2) ⊆ bases (2*scale m^2) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_through (by positivity)).mpr
      (((mem_through (by positivity)).mp hp).trans (by nlinarith [sq_nonneg (scale m)])),he⟩
  have h : bases (2*scale m^2) \ bases (scale m^2) ⊆ searchBand m := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine mem_search.mpr ⟨he.1,le_of_not_gt (fun e => hq ?_),(mem_through (by positivity)).mp hp⟩
    exact mem_filter.mpr ⟨(mem_through (by positivity)).mpr e.le,he⟩
  apply le_trans _ (mass_mono h)
  exact (sub_eq_of_eq_add (sum_sdiff hh).symm).le

theorem search_product : ∀ᶠ m : ℕ in atTop, 2*block m < primeProduct (searchBand m) := by
  have ht := (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp scale_atTop
  have hb := bases_limit.comp ht
  have hc := bases_limit.comp (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  filter_upwards [hb.eventually_lt_const (by norm_num : (1:ℝ) < 5/4),
    hc.eventually_const_lt (by norm_num : (7:ℝ)/8 < 1),
    scale_atTop.eventually_gt_atTop 4,topRatio_limit.eventually_lt_const (by norm_num : (1:ℝ) < 2)]
    with m h₁ h₂ hm h₃
  have hs : 0 < scale m := by linarith
  simp only [Function.comp_apply] at h₁ h₂
  rw [div_lt_iff₀ (by positivity)] at h₁
  rw [lt_div_iff₀ (by positivity)] at h₂
  rw [topRatio,div_lt_iff₀ hs] at h₃
  have hp := block_pos m
  have hlog : Real.log (2*(block m:ℝ)) < Real.log (primeProduct (searchBand m)) := by
    rw [primeProduct_log (fun _ he => (mem_search.mp he).1)]
    nlinarith only [h₁,h₂,h₃,search_mass m,mul_pos hs (sub_pos.mpr hm)]
  by_contra! h
  have hn := primeProduct_pos (s := searchBand m) (fun _ he => (mem_search.mp he).1)
  exact (not_le_of_gt hlog) (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h))

theorem search_eligible {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ cap m, ∀ p ∈ searchBand m, Large m p ∧ ratio m k p ≤ v := by
  let c : ℝ := (2/Real.log 2)/v + 1
  have hc : 0 < c := by unfold c; positivity
  have ht := curve_upper (K:=cap) tendsto_id cap_intensity tendsto_const_nhds hv hc
    (by unfold c; linarith)
  filter_upwards [ht,scale_atTop.eventually_gt_atTop 1,scale_atTop.eventually_gt_atTop c]
    with m h hm hm'
  intro k hk p hp
  obtain ⟨hp,hl,_⟩ := mem_search.mp hp
  have hs : 0 < scale m := by linarith
  constructor
  · have hh := Real.rpow_le_rpow_of_exponent_le hm.le (by norm_num : (2:ℝ)/3 ≤ 1)
    rw [Real.rpow_one] at hh
    exact hh.trans_lt ((by nlinarith : scale m < scale m^2).trans_le hl)
  · by_contra! h'
    have hh := h p hp (h'.le.trans (div_le_div_of_nonneg_right (score_mono hk p) hs.le))
    change (p:ℝ) < c*scale m at hh
    nlinarith only [hl,hh,mul_lt_mul_of_pos_right hm' hs]

theorem search_exists {v : ℝ} (hv : 0 < v) :
    ∀ᶠ m : ℕ in atTop, ∀ k ≤ cap m, ∀ n : ℕ, InBlock m n →
      ∃ p, FirstMissing m k n p v ∧ (p:ℝ) ≤ 2*scale m^2 := by
  filter_upwards [search_eligible hv,search_product] with m he hb
  intro k hk n hn
  have hp : ∃ p ∈ searchBand m, ¬p ∣ n := by
    by_contra! hh
    have hd := primeProduct_dvd (s:=searchBand m) (fun _ h => (mem_search.mp h).1) hh
    exact (not_le_of_gt hb) ((Nat.le_of_dvd hn.pos hd).trans hn.2.le)
  obtain ⟨q,hq,hnq⟩ := hp
  have hu := he k hk q hq
  let P (p : ℕ) := p.Prime ∧ Large m p ∧ ratio m k p ≤ v ∧ ¬p ∣ n
  have hh : ∃ p, P p := ⟨q,(mem_search.mp hq).1,hu.1,hu.2,hnq⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Nat.find_spec hh
  have ht : Nat.find hh ≤ q := Nat.find_min' hh ⟨(mem_search.mp hq).1,hu.1,hu.2,hnq⟩
  exact ⟨Nat.find hh,⟨h₁,h₂,h₃,h₄,fun p a b c d => Nat.find_min' hh ⟨a,b,c,d⟩⟩,
    (by exact_mod_cast ht : (Nat.find hh:ℝ) ≤ q).trans (mem_search.mp hq).2.2⟩

end
end Arithmetic
