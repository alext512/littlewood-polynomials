import Arithmetic.IndependentResidues
import Arithmetic.ContinuousCore

/-! Remove exactly the large primes dividing the new length, then
identify the remaining tail and its independent complementary period. -/
namespace Arithmetic.ContinuousTime
open Finset Polynomial
open scoped Classical
noncomputable section

def active (m n k : ℕ) (a : ℝ) :=
  (short m k a).filter (fun d => ¬ Large m d.minFac ∨ ¬d ∣ n)

def tail (m k : ℕ) (s : Finset ℕ) (u : ℝ) :=
  s.filter (fun d => Large m d.minFac ∧ ratio m k d ≤ u)

variable {m n k p : ℕ} {a u v : ℝ} {G : ℤ[X]} {s : Finset ℕ}

theorem mem_active : p ∈ active m n k a ↔ p ∈ short m k a ∧
    (¬Large m p.minFac ∨ ¬p ∣ n) := mem_filter

theorem mem_tail : p ∈ tail m k s u ↔ p ∈ s ∧ Large m p.minFac ∧ ratio m k p ≤ u := mem_filter

theorem active_short (m n k : ℕ) (a : ℝ) : active m n k a ⊆ short m k a := filter_subset _ _

theorem active_full (m n k : ℕ) (a : ℝ) : active m n k a ⊆ full m k :=
  (active_short _ _ _ _).trans (short_sub _ _ _)

theorem active_pow (m n k : ℕ) (a : ℝ) : ∀ d ∈ active m n k a, IsPrimePow d :=
  fun _ hd => powers_primePow (active_full _ _ _ _ hd)

theorem active_pos (m n k : ℕ) (a : ℝ) : 0 < (active m n k a).lcm id :=
  lcm_pos (active_pow _ _ _ _)

theorem active_cut (hm : Broad m) (hk : k ≤ cap m) (n : ℕ) (a : ℝ) :
    Cut (full m k) (active m n k a) ((active m n k a).lcm id) := by
  refine cut_lcm (fun _ hd => powers_primePow hd) (active_full _ _ _ _) ?_
  intro p hp hx
  apply hm.lone hk (Subset.refl _) hp
  exact of_not_not fun h => hx (mem_active.mpr ⟨mem_short.mpr ⟨hp,.inl h⟩,.inl h⟩)

theorem active_erase (hm : Broad m) (hk : k ≤ cap m) (hl : Large m p.minFac) (n : ℕ) (a : ℝ) :
    Cut (full m k) ((active m n k a).erase p) (((active m n k a).erase p).lcm id) := by
  refine cut_lcm (fun _ hd => powers_primePow hd)
    ((erase_subset _ _).trans (active_full _ _ _ _)) ?_
  intro q hq h
  by_cases he : q = p
  · subst q
    exact hm.lone hk (Subset.refl _) hq hl
  exact ((active_cut hm hk n a).remove q hq (fun hh => h (mem_erase.mpr ⟨he,hh⟩))).1

theorem active_affordable (hm : 0 < m) (k n : ℕ) (a : ℝ) :
    Affordable k n (full m k) (active m n k a) (sizeAt m a) := by
  refine ⟨(sizeAt_pos _ _).le,?_⟩
  intro p hp hx hn
  exact (short_affordable hm k n a).2 p hp (fun h => hx (mem_active.mpr ⟨h,.inr hn⟩)) hn

theorem active_erase_affordable (hm : 0 < m) (hp : p ∈ active m n k a) (hl : Large m p.minFac) :
    Affordable k n (full m k) ((active m n k a).erase p) (sizeAt m (ratio m k p)) := by
  have ha := (mem_short.mp (mem_active.mp hp).1).2.resolve_left (not_not.mpr hl)
  refine ⟨(sizeAt_pos _ _).le,?_⟩
  intro d hd hx hn
  by_cases he : d = p
  · rw [he,cost_ratio hm]
  exact ((active_affordable hm k n a).2 d hd
    (fun h => hx (mem_erase.mpr ⟨he,h⟩)) hn).trans (sizeAt_mono m ha)

theorem active_core (hp : FirstMissing m k n p v) (hm : Broad m) (hk0 : 0 < k) (hk : k ≤ cap m)
    (ha : Parity n (orderPoly m k) (listPoly (short m k a)) G) (u : ℝ) :
    active m n k a \ tail m k (active m n k a) u ⊆ core m k u (ratio m k p) v := by
  intro q hq
  obtain ⟨hq,ht⟩ := mem_sdiff.mp hq
  obtain ⟨hd,hx⟩ := mem_active.mp hq
  refine mem_core.mpr ⟨short_sub _ _ _ hd,?_⟩
  rcases hx with hx|hx
  · exact .inl hx
  by_cases hl : Large m q.minFac
  · refine .inr ⟨lt_of_not_ge (fun e => ht (mem_tail.mpr ⟨hq,hl,e⟩)),?_⟩
    intro he
    apply hx
    rcases mem_union.mp he with he|he
    · exact ha.forced hm hk0 hk he
    · exact hp.band_dvd hm hk q he
  exact .inl hl

end
end Arithmetic.ContinuousTime
