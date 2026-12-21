import Arithmetic.PrimeProducts
import Arithmetic.PairCriterion

/-! Arithmetic cuts and the logarithmic size of the genuine period
of a list. Only large primes contribute to the leading term. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

variable {m k p : ℕ} {s t : Finset ℕ} {a x : ℝ} {M K : ℕ → ℕ} {S : ℕ → Finset ℕ}

theorem Lone.avoids (hp : Lone p s) (hs : ∀ d ∈ s, IsPrimePow d)
    (ht : t ⊆ s) (hn : p ∉ t) : ¬p ∣ t.lcm id := by
  apply hp.prime.coprime_iff_not_dvd.mp
  have hd : t.lcm id ∣ primeProduct t := Finset.lcm_dvd fun _ hd => dvd_prod_of_mem id hd
  apply Nat.Coprime.of_dvd_right hd
  apply Nat.Coprime.prod_right
  intro d h
  apply hp.prime.coprime_iff_not_dvd.mpr
  intro hpd
  have he : d.minFac = p := by
    obtain ⟨q,i,hq,he⟩ := power_cases (hs d (ht h))
    rw [he] at hpd ⊢
    rw [minFac_pow_succ hq]
    exact ((Nat.prime_dvd_prime_iff_eq hp.prime hq).mp (hp.prime.dvd_of_dvd_pow hpd)).symm
  exact hn ((hp.only d (ht h) he) ▸ h)

theorem Lone.avoids_period (hp : Lone p s) (hs : ∀ d ∈ s, IsPrimePow d)
    (ht : t ⊆ s) (hn : p ∉ t) (m k : ℕ) : ¬p ∣ period m k t := by
  have hh : Nat.Coprime p (oddPeriod t) :=
    Nat.Coprime.of_dvd_right (Finset.lcm_mono (filter_subset _ _))
      (hp.prime.coprime_iff_not_dvd.mpr (hp.avoids hs ht hn))
  have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hp.odd).symm
  exact hp.prime.coprime_iff_not_dvd.mp (hh.mul_right (h2.pow_right _))

theorem cut_lcm (hs : ∀ d ∈ s, IsPrimePow d) (ht : t ⊆ s)
    (hh : ∀ p ∈ s, p ∉ t → Lone p s) : Cut s t (t.lcm id) :=
  ⟨ht,fun _ hd => Finset.dvd_lcm (f := id) hd,fun p hp hn =>
    ⟨hh p hp hn,(hh p hp hn).avoids hs ht hn⟩⟩

theorem cut_period (hs : ∀ d ∈ s, IsPrimePow d) (ht : t ⊆ s)
    (hh : ∀ p ∈ s, p ∉ t → Lone p s) (hr : Roster m k t) :
    Cut s t (period m k t) :=
  ⟨ht,fun _ hd => hr.period_multiple hd,fun p hp hn =>
    ⟨hh p hp hn,(hh p hp hn).avoids_period hs ht hn m k⟩⟩

theorem Roster.period_lower (hr : Roster m k s) (hm : Broad m) (hs : s ⊆ full m k) :
    mass (heavy m s) ≤ Real.log (period m k s) := by
  have hp := heavy_prime hm hr.bound hs
  have he := primeProduct_dvd hp (fun _ hd => hr.period_multiple (mem_heavy.mp hd).1)
  rw [← primeProduct_log hp]
  exact Real.log_le_log (by exact_mod_cast primeProduct_pos hp)
    (by exact_mod_cast Nat.le_of_dvd (period_pos _ _ _) he)

theorem Roster.period_upper (hr : Roster m k s) (hm : Broad m) (hs : s ⊆ full m k) :
    Real.log (period m k s) ≤ baseCost m + mass (heavy m s) + 15*Real.log m := by
  have hp := oddPeriod_pos s
  have hh : 0 < 2^binaryPower m k s := by positivity
  have hl := lcm_pos (s := s) (fun _ hd => hr.primePow hd)
  have he : oddPeriod s ≤ s.lcm id :=
    Nat.le_of_dvd hl (Finset.lcm_mono (filter_subset _ _))
  rw [period,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  apply add_le_add
  · exact (Real.log_le_log (by exact_mod_cast hp)
      (by exact_mod_cast he : (oddPeriod s:ℝ) ≤ (↑(s.lcm id:ℕ):ℝ))).trans
      (lcm_log_upper hm hr.bound hs)
  · have hb := Real.log_le_log (by exact_mod_cast hh)
      (by exact_mod_cast hr.period_cofactor :
        (↑(2^binaryPower m k s:ℕ):ℝ) ≤ (m:ℝ)^15)
    rwa [Real.log_pow,Nat.cast_ofNat] at hb

theorem Regime.period_limit (h : Regime M K x)
    (hs : ∀ᶠ i in atTop, Roster (M i) (K i) (S i) ∧ S i ⊆ full (M i) (K i))
    (ha : Tendsto (fun i => mass (heavy (M i) (S i)) / scale (M i)) atTop (𝓝 a)) :
    Tendsto (fun i => Real.log (period (M i) (K i) (S i))/scale (M i)) atTop (𝓝 a) := by
  have hu := ((baseCost_zero.comp h.blocks).add ha).add ((logm_scale_zero.comp h.blocks).const_mul 15)
  rw [zero_add,mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hu ?_ ?_
  · filter_upwards [h.large,hs,h.blocks.eventually_gt_atTop 0] with i hm hh hi
    exact div_le_div_of_nonneg_right (hh.1.period_lower hm hh.2) (scale_pos hi).le
  · filter_upwards [h.large,hs,h.blocks.eventually_gt_atTop 0] with i hm hh hi
    simp only [Function.comp_apply,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (hh.1.period_upper hm hh.2) (scale_pos hi).le

end
end Arithmetic
