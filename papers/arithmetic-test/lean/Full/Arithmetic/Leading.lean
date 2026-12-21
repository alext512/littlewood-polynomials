import Arithmetic.Band

/-! The search takes place among all large primes. A strict inner band
shows that its first missing prime already occurs in the finite full list. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

structure FirstMissing (m k n p : ℕ) (v : ℝ) : Prop where
  prime : p.Prime
  large : Large m p
  upper : ratio m k p ≤ v
  missing : ¬ p ∣ n
  first : ∀ q : ℕ, q.Prime → Large m q → ratio m k q ≤ v → ¬ q ∣ n → p ≤ q

variable {m k n p : ℕ} {u v x : ℝ} {M K : ℕ → ℕ} {r : Bool}

theorem FirstMissing.mem (hp : FirstMissing m k n p v) (hm : 2 ≤ m)
    (hu : eps m ≤ ratio m k p) : p ∈ full m k :=
  (mem_full hm).mpr ⟨hp.prime.isPrimePow,hu⟩

theorem FirstMissing.band_dvd (hp : FirstMissing m k n p v) (hm : Broad m)
    (hk : k ≤ cap m) : ∀ q ∈ primeBand m k (ratio m k p) v, q ∣ n := by
  intro q hq
  obtain ⟨hq,hl,hlo,hhi⟩ := mem_primeBand.mp hq
  have he := hm.large_prime hk hq hl
  have := hm.room.1
  rw [he.minFac_eq] at hl
  by_contra hn
  exact (not_le_of_gt hlo) (ratio_anti (by omega) k hp.prime he (hp.first q he hl hhi hn))

theorem FirstMissing.common_dvd (hp : FirstMissing m k n p v) (hm : Broad m)
    (ho : Outer m n k r) : primeProduct (common m k (ratio m k p) v) ∣ n := by
  obtain ⟨_,hk0,hk,h⟩ := ho
  apply primeProduct_dvd (common_prime hm hk _ _)
  intro q hq
  rcases mem_union.mp hq with hf|hb
  · exact h.1.1.forced hm hk0 hk hf
  · exact hp.band_dvd hm hk q hb

theorem first_missing (hm : Broad m) (hk : k ≤ cap m) (hn : InBlock m n)
    (hu : eps m ≤ u) (hh : topRatio m < mass (primeBand m k u v)/scale m) :
    ∃ p ∈ primeBand m k u v, FirstMissing m k n p v := by
  have := hm.room.1
  have hm' : 0 < m := by omega
  have hprime : ∀ p ∈ primeBand m k u v, Nat.Prime p :=
    fun p hp => over_prime hm hk u p (mem_sdiff.mp hp).1
  let s := (primeBand m k u v).filter fun p => ¬ p ∣ n
  have hs : s.Nonempty := by
    by_contra h
    have hd : primeProduct (primeBand m k u v) ∣ n := primeProduct_dvd hprime
      (fun p hp => of_not_not fun hpn => h ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩)
    have he := (Nat.le_of_dvd hn.pos hd).trans hn.2.le
    rw [topRatio,div_lt_div_iff_of_pos_right (scale_pos hm'),← primeProduct_log hprime] at hh
    exact (not_le_of_gt hh) (Real.log_le_log (by exact_mod_cast primeProduct_pos hprime)
      (by exact_mod_cast he))
  let p := s.min' hs
  obtain ⟨hp,hd⟩ := mem_filter.mp (show p ∈ s from s.min'_mem hs)
  have he := hprime p hp
  obtain ⟨_,hl,hlo,hhi⟩ := mem_primeBand.mp hp
  rw [he.minFac_eq] at hl
  refine ⟨p,hp,he,hl,hhi,hd,?_⟩
  intro q hq hL hv hnq
  by_contra! h
  have hr := hlo.trans_le (ratio_anti hm' k hq he h.le)
  have hq' := (mem_full (by omega : 2 ≤ m)).mpr ⟨hq.isPrimePow,hu.trans hr.le⟩
  have hhq : q ∈ s := mem_filter.mpr ⟨mem_primeBand.mpr
    ⟨hq',by rwa [hq.minFac_eq],hr,hv⟩,hnq⟩
  exact (not_le_of_gt h) (s.min'_le q hhq)

theorem Regime.first_missing (h : Regime M K x) (hu : 0 < u) (hv : u ≤ v)
    (hh : 1 < x/u - x/v) :
    ∀ᶠ i in atTop, ∀ n : ℕ, InBlock (M i) n →
      ∃ p ∈ primeBand (M i) (K i) u v, FirstMissing (M i) (K i) n p v := by
  have ht := h.band_limit tendsto_const_nhds hu (hu.trans_le hv) (Eventually.of_forall fun _ => hv)
  filter_upwards [h.large,h.orders,(eps_zero.comp h.blocks).eventually_lt_const hu,
    (topRatio_limit.comp h.blocks).eventually_lt ht hh] with i hm hk h0 h1
  exact fun _ hn => Arithmetic.first_missing hm hk.2 hn h0.le h1

end
end Arithmetic
