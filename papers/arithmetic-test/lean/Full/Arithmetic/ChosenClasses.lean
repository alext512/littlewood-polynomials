import Arithmetic.BinaryPoint
import Arithmetic.PlanExistence

/-! Gluing with given permissible local choices. This lets the criterion
use the actual norms of the proposed corrections. -/
namespace Arithmetic.ContinuousTime
open Legendre Finset Polynomial
noncomputable section

variable {m n k J p : ℕ} {s t : Finset ℕ} {r : Bool} {G H : ℤ[X]} {g : ℕ → ℕ → ℝ}

theorem insert_choice (hp : Lone p s) (hs : Roster m k s) (ht : t ⊆ s) (hne : p ∉ t)
    (htg : Admissible n r (orderPoly m k) (listPoly t) G)
    (hh : Admissible n r (orderPoly m k) (listPoly {p}) H) :
    ∃ B, Admissible n r (orderPoly m k) (listPoly (insert p t)) B ∧
      listPoly t ∣ G - B ∧ listPoly {p} ∣ H - B := by
  have hc : IsCoprime (listPoly {p}) (listPoly t) := by
    simpa [listPoly] using hp.list hs ht hne
  obtain ⟨B,hpB,htB⟩ := separate_classes hc H G
  have hhB := hh.change (by simpa using hp.prime.pos) hpB
  have hgB := htg.change (fun _ hd => (hs.primePow (ht hd)).pos) htB
  refine ⟨B,?_,htB,hpB⟩
  simpa only [listPoly,prod_insert hne,prod_singleton] using
    Admissible.product hs.monic hc hhB hgB

theorem glue_choices (hs : Roster m k s) (hc : Cut s t J)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G) (Y : ℕ → ℤ[X])
    (hy : ∀ p ∈ s \ t, Admissible n r (orderPoly m k) (listPoly {p}) (Y p)) :
    ∃ B, Admissible n r (orderPoly m k) (listPoly s) B ∧ listPoly t ∣ G - B ∧
      ∀ p ∈ s \ t, listPoly {p} ∣ Y p - B := by
  have aux (u : Finset ℕ) (hu : u ⊆ s \ t) :
      ∃ B, Admissible n r (orderPoly m k) (listPoly (u ∪ t)) B ∧ listPoly t ∣ G - B ∧
        ∀ p ∈ u, listPoly {p} ∣ Y p - B := by
    induction u using Finset.induction_on with
    | empty => exact ⟨G,by simpa using ha,by simp,by simp⟩
    | @insert p u hp ih =>
      have hd := hu (mem_insert_self _ _)
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hd
      have hu' := (subset_insert p u).trans hu
      obtain ⟨H,hH,hGH,hh⟩ := ih hu'
      have hi : u ∪ t ⊆ s := union_subset (hu'.trans sdiff_subset) hc.sub
      obtain ⟨B,hB,hHB,hpB⟩ := insert_choice (hc.remove p h₁ h₂).1 hs hi
        (by simp [hp,h₂]) hH (hy p hd)
      refine ⟨B,by rwa [insert_union],?_,?_⟩
      · simpa using dvd_add hGH ((list_dvd subset_union_right).trans hHB)
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact hpB
        have hqu : {q} ⊆ u ∪ t := singleton_subset_iff.mpr (mem_union_left _ hq)
        simpa using dvd_add (hh q hq) ((list_dvd hqu).trans hHB)
  simpa only [sdiff_union_of_subset hc.sub] using aux (s \ t) (Subset.refl _)

/-- Compatibility at a single missing prime. There is no global completion assumption. -/
def LocalChoice (m n k p : ℕ) (r : Bool) (g : ℕ → ℝ) : Prop :=
  ∃ Y, Admissible n r (orderPoly m k) (listPoly {p}) Y ∧
    ∀ z : ℂ, IsPrimitiveRoot z p → residueMean p g z = required m n k Y z 0

theorem choose_zeros (hs : Roster m k s) (hn : 0 < n) (hc : Cut s t J)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G)
    (hg : ∀ p ∈ missing n s t, LocalChoice m n k p r (g p)) :
    ∃ B, Admissible n r (orderPoly m k) (listPoly s) B ∧ listPoly t ∣ G - B ∧
      Matches m n k s t B g := by
  have he (p : ℕ) (hp : p ∈ s \ t) :
      ∃ Y, Admissible n r (orderPoly m k) (listPoly {p}) Y ∧
        (p ∣ n → Y = 0) ∧ (¬p ∣ n →
          ∀ z : ℂ, IsPrimitiveRoot z p → residueMean p (g p) z = required m n k Y z 0) := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    by_cases hd : p ∣ n
    · exact ⟨0,((hc.remove p h₁ h₂).1.zero_component hs hn hd ha.1.dvd r).2.2,
        fun _ => rfl,fun h => (h hd).elim⟩
    · obtain ⟨Y,hY,hy⟩ := hg p (mem_filter.mpr ⟨hp,hd⟩)
      exact ⟨Y,hY,fun h => (hd h).elim,fun _ => hy⟩
  choose! Y hY hd hy using he
  obtain ⟨B,hB,hG,hpB⟩ := glue_choices hs hc ha Y hY
  have hh (p : ℕ) (hp : p ∈ s \ t) (z : ℂ) (hz : IsPrimitiveRoot z p)
      (i : ℕ) (hi : i ≤ mult m k p) :
      required m n k (Y p) z i = required m n k B z i := by
    have hh := (mem_sdiff.mp hp).1
    refine class_moments hs (singleton_subset_iff.mpr hh) (hpB p hp)
      ⟨p,mem_insert_of_mem (mem_singleton_self _),hz,?_⟩
    rw [Grid.depth,if_neg (hs.primePow hh).ne_one]
    exact Nat.lt_succ.mpr hi
  refine ⟨B,hB,hG,?_,?_⟩
  · intro p hp hpn z hz i hi
    have hv (j : ℕ) : pair 0 z j = 0 := by simpa only [sub_self] using pair_sub 0 0 z j
    rw [← hh p hp z hz i hi,hd p hp hpn,required,datum,mul_zero,Polynomial.map_zero]
    simp only [hv,mul_zero,sum_const_zero,zero_div]
  · intro p hp z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact (hy p h h' z hz).trans (hh p h z hz 0 (Nat.zero_le _))

end
end Arithmetic.ContinuousTime
