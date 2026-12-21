import Arithmetic.ActivePrimes
import Arithmetic.ContinuousSavings

/-! If no single prime passes (58), summing the projection errors
over the actual tail gives (61). -/
namespace Arithmetic.ContinuousTime
open Filter Finset
open Residues (mean)
open scoped Classical
noncomputable section

def without (s : Finset ℕ) (p : ℕ) (F : Profile) :=
  condition (s.lcm id) ((s.erase p).lcm id) F

def NoSlot (m k : ℕ) (s : Finset ℕ) (F : Profile) (v γ : ℝ) :=
  ∀ p ∈ s, Large m p.minFac → ratio m k p ≤ v →
    slack ((s.erase p).lcm id) (without s p F) < sizeAt m (ratio m k p - 1 + γ)

variable {m k p : ℕ} {a b u v γ τ : ℝ} {F : Profile} {s : Finset ℕ}

theorem without_eq (hs : ∀ q ∈ s, IsPrimePow q) (hp : Lone p s)
    (h : RegularProfile (s.lcm id) F 1) (r : ℕ) (t : ℝ) :
    without s p F r t = mean p (fun d => F (r+d*(s.erase p).lcm id) t) :=
  project_prime hs hp (h.at_time t) r

theorem single_variation (hf : RegularProfile (s.lcm id) F 1) (h : NoSlot m k s F v γ)
    (hp : p ∈ s) (hl : Large m p.minFac) (hb : ratio m k p ≤ v) :
    variation (s.lcm id) F (without s p F) < 2*sizeAt m (ratio m k p-1+γ) :=
  (hf.fifty_nine (lcm_mono (erase_subset p s))).trans_lt
    (mul_lt_mul_of_pos_left (h p hp hl hb) (by norm_num))

theorem tail_total (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m) (hs : s ⊆ full m k)
    (hf : RegularProfile (s.lcm id) F 1) (h : NoSlot m k s F v γ) (hu : u ≤ v) :
    spread (s.lcm id) (means F) (projectRow (s.lcm id) ((s \ tail m k s u).lcm id) (means F)) ≤
      (m:ℝ)^5 * (2*sizeAt m (u-1+γ)) := by
  have hp (p) (hh : p ∈ tail m k s u) : Lone p s :=
    hm.lone hk hs (mem_tail.mp hh).1 (mem_tail.mp hh).2.1
  refine (telescope (fun _ hd => powers_primePow (hs hd)) hf.periodic_means hp).trans ?_
  refine (sum_le_card_nsmul _ _ (2*sizeAt m (u-1+γ)) ?_).trans ?_
  · intro p hh
    obtain ⟨hp,hl,hb⟩ := mem_tail.mp hh
    refine (hf.spread_condition (lcm_mono (erase_subset p s))).trans ?_
    exact mul_le_mul_of_nonneg_left ((h p hp hl (hb.trans hu)).le.trans
      (sizeAt_mono _ (by linarith))) (by norm_num)
  · have hc := count_subset (full_roster hm.room hk0 hk)
      (D := tail m k s u) ((filter_subset _ _).trans hs)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (mul_nonneg (by norm_num) (sizeAt_pos _ _).le)

theorem tail_factor (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, 2*(m:ℝ)^5 ≤ sizeAt m γ :=
  ((growth_poly tendsto_id 5).const_mul tendsto_id (by norm_num : (0:ℝ) ≤ 2)).bound _ hg

theorem sixty_one (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m) (hs : s ⊆ full m k)
    (hf : RegularProfile (s.lcm id) F 1) (h : NoSlot m k s F v γ)
    (hu : b-τ ≤ v) (hg : 2*(m:ℝ)^5 ≤ sizeAt m γ) :
    spread (s.lcm id) (means F)
      (projectRow (s.lcm id) ((s \ tail m k s (b-τ)).lcm id) (means F)) ≤
        sizeAt m (b-1-τ+2*γ) := by
  refine (tail_total hm hk0 hk hs hf h hu).trans ?_
  rw [show b-1-τ+2*γ = γ+(b-τ-1+γ) by ring,sizeAt_add m γ]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hg (sizeAt_pos _ _).le)

end
end Arithmetic.ContinuousTime
