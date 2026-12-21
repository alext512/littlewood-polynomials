import Arithmetic.ComponentGrade

/-! Simultaneous construction of all prime components at a single
grade, including the empty list. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {l : ℕ} {s : Finset ℕ} {G : ℤ[X]} {r : Bool}

theorem factorization (s : Finset ℕ) :
    ∏ p ∈ s.image Nat.minFac, listPoly (part s p) = listPoly s :=
  prod_fiberwise_of_maps_to (fun _ hd => mem_image_of_mem Nat.minFac hd) _

theorem simultaneous (hs : ∀ d ∈ s, IsPrimePow d) :
    listPoly s ∣ G ↔ ∀ p ∈ s.image Nat.minFac, listPoly (part s p) ∣ G := by
  constructor
  · intro h p _
    exact (list_dvd (filter_subset _ s)).trans h
  · intro h
    rw [← factorization s]
    exact prod_dvd_of_coprime (fun _ _ _ _ hne => pairwise hs hne) h

theorem Complete.assemble (hs : Complete s) (hl : (listPoly s).natDegree ≤ l)
    (F : ℕ → ℤ[X]) (r : Bool) (hf : ∀ p ∈ s.image Nat.minFac,
      r = true → ClassMirror (listPoly (part s p)) (F p) l) :
    ∃ B, B.natDegree ≤ l ∧
      (∀ p ∈ s.image Nat.minFac, listPoly (part s p) ∣ F p - B) ∧
      (r = true → reflect l B = B) := by
  classical
  choose! A ha he hother hr using fun p hp => hs.single hp hl (F p) r (hf p hp)
  refine ⟨∑ p ∈ s.image Nat.minFac, A p,natDegree_sum_le_of_forall_le _ _ ha,?_,?_⟩
  · intro p hp
    rw [← add_sum_erase _ A hp,← sub_sub]
    refine dvd_sub (he p hp) (Finset.dvd_sum fun q hq => ?_)
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    refine (list_dvd ?_).trans (hother q hq)
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,fun h' => hne (h'.symm.trans h)⟩
  · intro h
    ext i
    rw [coeff_reflect,finset_sum_coeff,finset_sum_coeff]
    exact sum_congr rfl fun p hp => by rw [← coeff_reflect,hr p hp h]

theorem Complete.lift (hs : Complete s) (hl : (listPoly s).natDegree ≤ l)
    (G : ℤ[X]) (r : Bool) (hg : r = true → ClassMirror (listPoly s) G l) :
    ∃ B, B.natDegree ≤ l ∧ listPoly s ∣ G - B ∧
      (r = true → reflect l B = B) ∧ (listPoly s = 1 → B = 0) := by
  by_cases hv : listPoly s = 1
  · exact ⟨0,by simp,by rw [hv]; exact one_dvd _,by simp,fun _ => rfl⟩
  obtain ⟨B,hb,he,hr⟩ := hs.assemble hl (fun _ => G) r fun p _ h =>
    (list_dvd (show part s p ⊆ s from filter_subset _ _)).trans (hg h)
  exact ⟨B,hb,(simultaneous hs.power).mpr he,hr,fun h => (hv h).elim⟩

end
end Arithmetic.Component
