import Arithmetic.ActiveLimits

/-! The estimates (61)–(65) with the actual retained core and one
independent replacement of the first missing prime. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial
noncomputable section

variable {m n J k p : ℕ} {a η τ γ ρ δ : ℝ} {F : Profile} {G : ℤ[X]} {r : Bool}

theorem active_estimates
    (h : Instance m n k J (full m k) (short m k a) r G F ρ δ (sizeAt m (a+2*η-1)))
    (hm : Broad m) (ha : eps m ≤ a) (hp : FirstMissing m k n p (1-η))
    (hl : PrimeLimits m n k J p a η τ γ)
    (hx : NoSlot m k (active m n k a) (remaining m n k J a F) (1-η) γ) :
    let b := ratio m k p
    let A := (active m n k a).lcm id
    let L := (retainedCore m n k a (b-τ)).lcm id
    let M := ((active m n k a).erase p).lcm id
    let u := means (remaining m n k J a F)
    let c := projectRow A L u
    spread A u c ≤ sizeAt m (b-1-τ+2*γ) ∧
    sizeAt m (b-1)/4 ≤ pairMean p L M c ∧
    pairMean p L M c ≤ 4 * sizeAt m (b-1+γ) ∧
    (L:ℝ)*p*pairMean p L M c ≤ sizeAt m (-γ) ∧
    (∀ d < p, ∀ j < L, separation M c d j ≤ sizeAt m (-γ)) ∧
    1/(2*(L:ℝ)) ≤ probability A u (sizeAt m (b-1)) := by
  intro b A L M u c
  have hm' := h.large
  have hf := active_pos m n k a
  have hh : RegularProfile A (remaining m n k J a F) 1 := h.unit.conditioned hf
  have hc : 0 < L := retainedCore_pos _ _ _ _ _
  have hL : L ∣ A := lcm_mono (core_active _ _ _ _ _)
  have hM : M ∣ A := lcm_mono (erase_subset _ _)
  have hpc := first_active hp (by omega) ha hl.kept (sub_lt_self _ hl.tau)
  have hpa := core_active _ _ _ _ _ hpc
  have hlarge : Large m p.minFac := by rw [hp.prime.minFac_eq]; exact hp.large
  have hp' := hm.lone h.short.bound (short_sub _ _ a) (active_short _ _ _ _ hpa) hlarge
  have hpm : ¬p ∣ M := hp'.avoids (fun _ hd => h.short.primePow hd)
    ((erase_subset _ _).trans (active_short _ _ _ _)) (not_mem_erase _ _)
  have h1 : spread A u c ≤ sizeAt m (b-1-τ+2*γ) :=
    sixty_one hm h.short.pos h.short.bound (active_full _ _ _ _) hh hx
      ((sub_le_self b hl.tau.le).trans hp.upper) hl.factor
  have h2 : sizeAt m (b-1)/4 ≤ pairMean p L M c :=
    active_lower h hp' hp.missing hL (dvd_lcm (f:=id) hpc) hpm hl.base.grid
  have h3 : pairMean p L M c ≤ 4*sizeAt m (b-1+γ) :=
    (hh.resample_upper hp.prime.pos hL hM).trans (mul_le_mul_of_nonneg_left
      (hx p hpa hlarge hp.upper).le (by norm_num))
  have hLL : L ≤ corePeriod m k (b-τ) b (1-η) :=
    retainedCore_le hp hm h.short.pos h.short.bound h.classData.1 _
  have hL' := (show (L:ℝ) ≤ _ by exact_mod_cast hLL :
    (L:ℝ) ≤ (corePeriod m k (b-τ) b (1-η):ℝ)).trans hl.cap
  have hq := extra_le hm.room.1 hm.room.2.1 h.short.bound (h.short.sub hp'.mem)
  have h4 : (L:ℝ)*p*pairMean p L M c ≤ sizeAt m (-γ) :=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (hl.decay L hL' hq hp.upper)
  exact ⟨h1,h2,h3,h4,fun d hd j hj => (pair_cap hp.prime.pos hc M c hd hj).trans h4,
    sixty_four hh.periodic_means hh.mean_bound (project_periodic hh.periodic_means L)
      hL hf hp.prime.pos (sizeAt_pos _ _) h2 (h1.trans_lt hl.tail) (h4.trans hl.tiny.le)⟩

theorem active_gain
    (h : Instance m n k J (full m k) (short m k a) r G F ρ δ (sizeAt m (a+2*η-1)))
    (hm : Broad m) (ha : eps m ≤ a) (hp : FirstMissing m k n p (1-η))
    (hl : PrimeLimits m n k J p a η τ γ)
    (hx : NoSlot m k (active m n k a) (remaining m n k J a F) (1-η) γ) :
    sizeAt m (a+η-1) ≤ slack ((active m n k a).lcm id)
      (smoothed (sizeAt m (a+2*η-1)) (remaining m n k J a F)) := by
  have hh := (active_estimates h hm ha hp hl hx).2.2.2.2.2
  have he := retainedCore_le hp hm h.short.pos h.short.bound h.classData.1 (ratio m k p - τ)
  have he' : (↑((retainedCore m n k a (ratio m k p - τ)).lcm id):ℝ) ≤
      corePeriod m k (ratio m k p - τ) (ratio m k p) (1-η) := by exact_mod_cast he
  exact (hl.gain _ (retainedCore_pos _ _ _ _ _) (he'.trans hl.cap)).trans
    (sixty_five (h.unit.conditioned (active_pos m n k a)) hl.base.positive hl.base.small
      hl.base.step hh)

theorem active_restore
    (h : Instance m n k J (full m k) (short m k a) r G F ρ δ (sizeAt m (a+2*η-1)))
    (hm : Broad m) (ha : eps m ≤ a) (hp : FirstMissing m k n p (1-η))
    (hl : PrimeLimits m n k J p a η τ γ) :
    ProductRestored m n k (full m k) r δ := by
  by_cases hx : NoSlot m k (active m n k a) (remaining m n k J a F) (1-η) γ
  · have hmi := h.large
    exact h.project_smooth hl.base.cost hl.base.positive hl.base.small
      (active_cut hm h.short.bound n a) h.active_dvd (active_short _ _ _ _)
      (active_affordable (by omega) _ _ _) (hl.need.trans (active_gain h hm ha hp hl hx))
  · unfold NoSlot at hx
    push_neg at hx
    obtain ⟨q,hq,hq',_,hs⟩ := hx
    exact h.fifty_eight hm hq hq' hl.slot hs

end
end Arithmetic.ContinuousTime
