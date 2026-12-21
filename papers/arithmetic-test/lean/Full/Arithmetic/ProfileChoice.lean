import Arithmetic.ProfileNorm
import Arithmetic.MissingFee

/-! Explicit simultaneous choices for (52), using the exact ceiling
scalar of (50) and the true maxima of the resulting profiles. -/
namespace Arithmetic.ContinuousTime
open Filter Finset Polynomial
noncomputable section

variable {m n J k p : ℕ} {s t : Finset ℕ} {G : ℤ[X]} {r : Bool}

theorem one_local (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n) (hd : ¬p ∣ n)
    (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) (r : Bool) :
    ∃ g : ℕ → ℝ, LocalChoice m n k p r g ∧ Function.Periodic g p ∧
      Residues.mean p g = 0 ∧ supNorm p g ≤ amplitude m k p := by
  obtain ⟨B,hB,he⟩ := hp.fifty (r := r) hs hn hd hq
  have hr : Restored m k n p B :=
    ⟨fun h => (hd h).elim,fun _ z hz => (he z hz).trans (missing_fee hp.prime k)⟩
  obtain ⟨g,hg,hb,h0,hf⟩ := hr.profile hp hs hn hd
  refine ⟨g,⟨B,hB.restrict (singleton_subset_iff.mpr hp.mem),hf⟩,hg,?_,?_⟩
  · rw [Residues.mean,h0,zero_div]
  · exact (supNorm_le hp.prime.pos _ _).mpr fun i _ => hb i

theorem choose_local (hs : Roster m k s) (hn : InBlock m n) (hc : Cut s t J)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G) :
    ∃ g, (∀ p ∈ missing n s t, LocalChoice m n k p r (g p)) ∧
      (∀ p ∈ missing n s t, Function.Periodic (g p) p) ∧
      Residues.Centered (missing n s t) g ∧
      ∑ p ∈ missing n s t, supNorm p (g p) ≤ expense m k n s t := by
  have he (p : ℕ) (hp : p ∈ missing n s t) := one_local
    (hc.remove p (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_sdiff.mp (mem_filter.mp hp).1).2).1
      hs hn (mem_filter.mp hp).2 ha.1.dvd r
  choose! g hg hi h0 hb using he
  exact ⟨g,hg,hi,h0,sum_le_sum hb⟩

end
end Arithmetic.ContinuousTime
