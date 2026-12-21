import Arithmetic.ChosenClasses

/-! The observation (52) with the actual supremum of each correction
on its finite residue space. The input specifies a short class and
permissible corrections separately, never a global lift. -/
namespace Arithmetic.ContinuousTime
open Filter Finset Polynomial Legendre Asymptotics
open scoped Topology
noncomputable section

def supNorm (p : ℕ) (g : ℕ → ℝ) :=
  if h : p = 0 then (0:ℝ) else (range p).sup' (nonempty_range_iff.mpr h) (fun i => |g i|)

variable {m n h k J p : ℕ} {G : ℤ[X]} {s t : Finset ℕ} {r : Bool} {F : Profile}
    {g : ℕ → ℕ → ℝ} {a x θ ρ δ E : ℝ} {M K N H : ℕ → ℕ} {e : ℕ → ℝ}

theorem supNorm_le (hp : 0 < p) (g : ℕ → ℝ) (c : ℝ) :
    supNorm p g ≤ c ↔ ∀ i < p, |g i| ≤ c := by
  rw [supNorm,dif_neg hp.ne']
  exact ⟨fun h i hi => (Finset.le_sup' _ (mem_range.mpr hi)).trans h,
    fun h => Finset.sup'_le _ _ (fun i hi => h i (mem_range.mp hi))⟩

theorem Approximation.nonneg (hf : Approximation m n k J t G F E) (hk : 0 < k) : 0 ≤ E :=
  (norm_nonneg _).trans (hf 1 0 ⟨1,mem_insert_self _ _,IsPrimitiveRoot.one,
    by simpa [Grid.depth] using hk⟩)

theorem from_local_profiles (hm : Regular m) (hm' : 32768 ≤ m)
    (hn : InBlock m n) (hn' : m^36 ≤ n) (hs : Roster m k s) (hc : Cut s t J)
    (hJ : 0 < J) (hJn : J ≤ n) (hρ : 0 < ρ) (hr : ρ ≤ 1) (hb : Bounded J F (1-ρ))
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hf : Approximation m n k J t G F E) (he₀ : 0 ≤ E)
    (hg : ∀ p ∈ missing n s t, LocalChoice m n k p r (g p))
    (h0 : Residues.Centered (missing n s t) g)
    (hslot : ∑ p ∈ missing n s t, supNorm p (g p) ≤ slack J F/2)
    (hcost : δ + 336*(m:ℝ)^10*fullCost n J k (s \ t) E ≤ ρ/2) :
    ∃ B, Feasible n r (orderPoly m k) (listPoly s) B (1-δ) ∧ listPoly t ∣ G - B ∧
      Matches m n k s t B g := by
  obtain ⟨B,hB,he,hh⟩ := choose_zeros hs hn.pos hc ha hg
  have hp (p) (hp : p ∈ s \ t) := hc.remove p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have ht : Plan n J (s \ t) (missing n s t) F g (fun p => supNorm p (g p)) ρ := by
    refine ⟨hJ,hJn,fun p h => (hp p h).1.prime,?_,filter_subset _ _,h0,
      ⟨?_,hslot⟩,hρ,hr,hb⟩
    · intro p h
      exact ((hp p h).1.prime.coprime_iff_not_dvd.mpr (hp p h).2).symm
    · intro p h
      exact (supNorm_le (hp p (mem_filter.mp h).1).1.prime.pos (g p) _).mp le_rfl
  exact ⟨B,fifty_two hm hm' hn' hs hc hB (hf.change hs hc.sub he)
    he₀ ht hh hcost,he,hh⟩

end
end Arithmetic.ContinuousTime
