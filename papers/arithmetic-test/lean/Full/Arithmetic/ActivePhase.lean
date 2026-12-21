import Arithmetic.ActiveProjection

/-! The first missing phase persists after removing the dividing primes
and averaging the whole tail. Each remaining core coordinate has its
actual period given by the least common multiple of its list. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial Legendre
open scoped Classical
noncomputable section

def retainedCore (m n k : ℕ) (a u : ℝ) :=
  active m n k a \ tail m k (active m n k a) u

variable {m n J k p L M : ℕ} {a u v ρ δ d : ℝ} {F : Profile} {G : ℤ[X]} {r : Bool}

theorem core_active (m n k : ℕ) (a u : ℝ) : retainedCore m n k a u ⊆ active m n k a := sdiff_subset

theorem retainedCore_pos (m n k : ℕ) (a u : ℝ) : 0 < (retainedCore m n k a u).lcm id :=
  lcm_pos fun _ hd => active_pow _ _ _ _ _ (core_active _ _ _ _ _ hd)

theorem retainedCore_le (hp : FirstMissing m k n p v) (hm : Broad m) (hk0 : 0 < k)
    (hk : k ≤ cap m) (ha : Parity n (orderPoly m k) (listPoly (short m k a)) G) (u : ℝ) :
    (retainedCore m n k a u).lcm id ≤ corePeriod m k u (ratio m k p) v :=
  Nat.le_of_dvd (corePeriod_pos _ _ _ _ _) (lcm_mono (active_core hp hm hk0 hk ha u))

theorem first_active (hp : FirstMissing m k n p v) (hm : 2 ≤ m)
    (ha : eps m ≤ a) (hu : a ≤ u) (hub : u < ratio m k p) :
    p ∈ retainedCore m n k a u := by
  have h := hu.trans hub.le
  exact mem_sdiff.mpr ⟨mem_active.mpr ⟨mem_short.mpr ⟨hp.mem hm (ha.trans h),.inr h⟩,
    .inr hp.missing⟩,fun e => not_le.mpr hub (mem_tail.mp e).2.2⟩

theorem active_lower
    (h : Instance m n k J (full m k) (short m k a) r G F ρ δ d)
    (hp : Lone p (short m k a)) (hm : ¬p ∣ n)
    (hl : L ∣ (active m n k a).lcm id) (hpl : p ∣ L) (hpm : ¬p ∣ M)
    (he : gridCost m J n ≤ sizeAt m (ratio m k p - 1) / 4) :
    let A := (active m n k a).lcm id
    let V := remaining m n k J a F
    sizeAt m (ratio m k p - 1) / 4 ≤ pairMean p L M (projectRow A L (means V)) := by
  intro A V
  have ha := active_pos m n k a
  have hv : RegularProfile A V 1 := h.unit.conditioned ha
  obtain ⟨z,hz,hz'⟩ := hp.normalized_lower h.short h.length hm h.classData.1
  have hi : Sampled m k (short m k a) z 0 := by
    refine ⟨p,mem_insert_of_mem hp.mem,hz,?_⟩
    rw [Grid.depth,if_neg hp.prime.ne_one]
    exact Nat.succ_pos _
  have h₁ := (h.approx _ _ hi).trans ((grid_bound h.full h.large n J).trans he)
  have h₂ := norm_sub_norm_le (required m n k G z 0) (spectrum J F z 0)
  have h₃ : sizeAt m (ratio m k p - 1) / 4 ≤ ‖spectrum J F z 0‖ := by
    linarith only [h₁,h₂,hz']
  have h₄ : spectrum A V z 0 = spectrum J F z 0 :=
    h.unit.condition_spectrum h.active_dvd ((hz.pow_eq_one_iff_dvd _).mpr (hpl.trans hl)) _
  rw [← h₄,← hv.condition_spectrum hl ((hz.pow_eq_one_iff_dvd L).mpr hpl),spectrum_zero,
    hv.condition_means] at h₃
  exact h₃.trans (resample_lower (project_periodic hv.periodic_means L) hp.prime.pos hz hpl hpm)

end
end Arithmetic.ContinuousTime
