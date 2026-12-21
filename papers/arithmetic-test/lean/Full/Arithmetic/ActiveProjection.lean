import Arithmetic.TailProjection

/-! Drop the dividing primes at the start. Conditioning again on
one fewer prime agrees with the direct projection from the short list. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial Legendre
noncomputable section

variable {J L M m n k p : ℕ} {a v B ρ δ d E γ : ℝ} {F : Profile}
    {s t l : Finset ℕ} {G : ℤ[X]} {r : Bool}

theorem shorten_project {u : ℕ → ℝ} (hu : Function.Periodic u M)
    (hj : 0 < J) (hm : M ∣ J) (L : ℕ) :
    projectRow J L u = projectRow M L u := by
  funext r
  have he : Function.Periodic (fun i => u (r+i*L)) M := by
    intro i
    dsimp only
    rw [add_mul,← add_assoc,repeats hu (dvd_mul_right M L) _]
  exact mean_reduce he hm hj

theorem RegularProfile.condition_nested (h : RegularProfile J F B) (hl : L ∣ M) (hm : M ∣ J) :
    condition M L (condition J M F) = condition J L F := by
  funext r t
  change projectRow M L (projectRow J M (fun i => F i t)) r = _
  rw [← shorten_project (project_periodic (h.at_time t) M) h.pos hm,
    project_nested (h.at_time t) h.pos hl]
  rfl

theorem Approximation.smooth_sub (hf : Approximation m n k J t G F E) (hm : CostBound m)
    (hs : Roster m k s) (ht : t ⊆ s) (h : RegularProfile J F 1) (hd : 0 < d) (hu : d < 1/2) :
    Approximation m n k J t G (smoothed d F) (E + scale m^52*d^2) := by
  intro z i hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hf _ _ hi) ?_)
  obtain ⟨q,hq,hz,hi⟩ := hi
  rw [norm_sub_rev]
  exact smooth_spectrum hm hs.bound h hd hu (Nat.le_of_lt_succ (hi.trans_le (depth_le m k q)))
    (hz.norm'_eq_one (hs.index (insert_subset_insert 1 ht hq)).ne')

theorem Instance.project_smooth (h : Instance m n k J s t r G F ρ δ d) (hm : CostBound m)
    (hd : 0 < d) (hd' : d < 1/2) (hc : Cut s l L) (hl : L ∣ J) (ht : l ⊆ t)
    (he : Affordable k n s l E)
    (hb : 2*allowance m E ≤ slack L (ContinuousTime.smoothed d (condition J L F))) :
    ProductRestored m n k s r δ := by
  have hp := Nat.pos_of_dvd_of_pos hl h.bounded.pos
  have := quad_nonneg k
  exact restore_bound h.regular h.large h.length h.many h.full hc hp
    (Nat.le_of_dvd h.bounded.pos hl) h.fits h.pos h.radius
    ((h.bounded.conditioned hp).smoothed_bound hd).bound (h.classData.restrict ht)
    ((h.approx.conditioned h.bounded hl ht hc.keep).smooth_sub hm h.full hc.sub
      (h.unit.conditioned hp) hd hd') (by positivity) le_rfl he hb h.spareRoom

def remaining (m n k J : ℕ) (a : ℝ) (F : Profile) :=
  condition J ((active m n k a).lcm id) F

theorem Instance.active_dvd (h : Instance m n k J (Arithmetic.full m k) (Arithmetic.short m k a) r G F ρ δ d) :
    (active m n k a).lcm id ∣ J :=
  Finset.lcm_dvd fun q hq => h.cut.keep q (active_short _ _ _ _ hq)

theorem Instance.fifty_eight (h : Instance m n k J (Arithmetic.full m k) (Arithmetic.short m k a) r G F ρ δ d)
    (hm : Broad m) (hp : p ∈ active m n k a) (hl : Large m p.minFac)
    (hg : ∀ b, 2*allowance m (sizeAt m b) ≤ sizeAt m (b-1+γ))
    (hslot : sizeAt m (ratio m k p - 1 + γ) ≤
      slack (((active m n k a).erase p).lcm id)
        (without (active m n k a) p (remaining m n k J a F))) :
    ProductRestored m n k (Arithmetic.full m k) r δ := by
  have hd := lcm_mono (f:=id) (erase_subset p (active m n k a))
  have hi := h.large
  rw [without,remaining,h.bounded.condition_nested hd h.active_dvd] at hslot
  exact h.projection (active_erase hm h.short.bound hl n a) (hd.trans h.active_dvd)
    ((erase_subset _ _).trans (active_short _ _ _ _))
    (active_erase_affordable (by omega) hp hl) ((hg _).trans hslot)

end
end Arithmetic.ContinuousTime
