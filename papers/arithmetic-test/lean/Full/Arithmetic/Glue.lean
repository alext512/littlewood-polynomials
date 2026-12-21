import Arithmetic.Reset

/-! Simultaneous integral replacement. The original class on the
components retained for the moment comparison is unchanged. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

variable {m k n p : ℕ} {s t u : Finset ℕ} {G H L V W P : ℤ[X]} {r : Bool}

theorem separate_classes (h : IsCoprime V W) (G H : ℤ[X]) :
    ∃ L, V ∣ G - L ∧ W ∣ H - L := by
  obtain ⟨A,B,h⟩ := h
  refine ⟨G + V*(A*(H-G)),?_,?_⟩
  · rw [sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  · refine ⟨B*(H-G),?_⟩
    linear_combination -(H-G)*h

theorem Admissible.change (h : Admissible n r P (listPoly t) G)
    (ht : ∀ d ∈ t, 0 < d) (he : listPoly t ∣ G - L) :
    Admissible n r P (listPoly t) L :=
  ⟨h.1.replace he,fun hr => (classMirror_congr ht he).mp (h.2 hr)⟩

theorem Admissible.restrict (h : Admissible n r P (listPoly s) G) (ht : t ⊆ s) :
    Admissible n r P (listPoly t) G := by
  obtain ⟨⟨Q,hq,hb⟩,hr⟩ := h
  exact ⟨⟨Q,hq,(Polynomial.map_dvd _ (list_dvd ht)).trans hb⟩,
    fun he => (list_dvd ht).trans (hr he)⟩

theorem Admissible.product (hp : P.Monic) (h : IsCoprime V W)
    (hv : Admissible n r P V G) (hw : Admissible n r P W G) :
    Admissible n r P (V*W) G := by
  obtain ⟨⟨Q,hq,hv⟩,hr⟩ := hv
  obtain ⟨⟨Q',hq',hw⟩,hr'⟩ := hw
  have he := mul_left_cancel₀ (hp.map modTwo).ne_zero (hq'.symm.trans hq)
  subst Q'
  refine ⟨⟨Q,hq,?_⟩,fun hh => h.mul_dvd (hr hh) (hr' hh)⟩
  rw [Polynomial.map_mul]
  exact (h.map (mapRingHom modTwo)).mul_dvd hv hw

def Restored (m k n p : ℕ) (G : ℤ[X]) : Prop :=
  (p ∣ n → cyclotomic p ℤ ∣ G) ∧ (¬p ∣ n →
    ∀ z : ℂ, IsPrimitiveRoot z p → ‖aeval z (orderPoly m k * G)‖ ≤ fee k p)

theorem Restored.change (h : Restored m k n p G) (hp : 0 < p)
    (he : cyclotomic p ℤ ∣ G-H) : Restored m k n p H := by
  constructor
  · intro hn
    simpa using dvd_sub (h.1 hn) he
  · intro hn z hz
    have hh := (cyclo_dvd_iff hp hz _).mp he
    rw [_root_.map_sub,sub_eq_zero] at hh
    rw [map_mul,← hh,← map_mul]
    exact h.2 hn z hz

theorem Lone.restore (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n)
    (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) :
    ∃ G, Admissible n r (orderPoly m k) (listPoly {p}) G ∧ Restored m k n p G := by
  by_cases hd : p ∣ n
  · obtain ⟨Q,hQ⟩ := hq
    have hh := hp.binary_reset hs hn.pos hd hQ
    refine ⟨0,⟨⟨Q,hQ,?_⟩,fun _ => ?_⟩,fun _ => dvd_zero _,fun h => (h hd).elim⟩
    · simpa only [listPoly,prod_singleton,map_cyclotomic,Polynomial.map_zero,zero_sub,
        dvd_neg] using hh
    · simp [ClassMirror]
  · obtain ⟨G,hG,h⟩ := hp.upper (r := r) hs hn hd hq
    exact ⟨G,hG.restrict (singleton_subset_iff.mpr hp.mem),fun h => (hd h).elim,fun _ => h⟩

theorem Lone.glue (hp : Lone p s) (hs : Roster m k s) (hn : InBlock m n)
    (ht : t ⊆ s) (hne : p ∉ t)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G) :
    ∃ L, Admissible n r (orderPoly m k) (listPoly (insert p t)) L ∧
      listPoly t ∣ G-L ∧ Restored m k n p L := by
  obtain ⟨H,hH,hh⟩ := hp.restore (r := r) hs hn ha.1.dvd
  have hc : IsCoprime (listPoly {p}) (listPoly t) := by
    simpa [listPoly] using hp.list hs ht hne
  obtain ⟨L,hpL,htL⟩ := separate_classes hc H G
  have hhL := hH.change (by simpa using hp.prime.pos) hpL
  have hgL := ha.change (fun _ hd => (hs.primePow (ht hd)).pos) htL
  refine ⟨L,?_,htL,hh.change hp.prime.pos (by simpa [listPoly] using hpL)⟩
  simpa only [listPoly,prod_insert hne,prod_singleton] using
    Admissible.product hs.monic hc hhL hgL

theorem Roster.glue (hs : Roster m k s) (hn : InBlock m n)
    (ht : t ⊆ s) (hl : ∀ p ∈ s, p ∉ t → Lone p s)
    (ha : Admissible n r (orderPoly m k) (listPoly t) G) :
    ∃ L, Admissible n r (orderPoly m k) (listPoly s) L ∧
      listPoly t ∣ G-L ∧ ∀ p ∈ s, p ∉ t → Restored m k n p L := by
  have aux (u : Finset ℕ) (hu : u ⊆ s \ t) :
      ∃ L, Admissible n r (orderPoly m k) (listPoly (u ∪ t)) L ∧
        listPoly t ∣ G-L ∧ ∀ p ∈ u, Restored m k n p L := by
    induction u using Finset.induction_on with
    | empty => exact ⟨G,by simpa using ha,by simp,by simp⟩
    | @insert p u hp ih =>
      obtain ⟨hd,hne⟩ := mem_sdiff.mp (hu (mem_insert_self _ _))
      have hu' := (subset_insert p u).trans hu
      obtain ⟨H,hH,hGH,hh⟩ := ih hu'
      have hi : u ∪ t ⊆ s := union_subset (hu'.trans sdiff_subset) ht
      obtain ⟨L,hL,hHL,hpL⟩ := (hl _ hd hne).glue hs hn hi (by simp [hp,hne]) hH
      refine ⟨L,by rwa [insert_union],?_,?_⟩
      · simpa using dvd_add hGH ((list_dvd subset_union_right).trans hHL)
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact hpL
        have hqu : q ∈ u ∪ t := mem_union_left _ hq
        exact (hh q hq).change (hs.primePow (hi hqu)).pos ((dvd_prod_of_mem _ hqu).trans hHL)
  obtain ⟨L,hL,hGL,hh⟩ := aux (s \ t) (Subset.refl _)
  rw [sdiff_union_of_subset ht] at hL
  exact ⟨L,hL,hGL,fun p hp h => hh p (mem_sdiff.mpr ⟨hp,h⟩)⟩

end
end Arithmetic
