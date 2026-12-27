import Arithmetic.Classes

/-! Transport under a change of representative and a reduction of the list. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a b c : ℝ} {r : Bool} {P V G H : ℤ[X]} {s t : Finset ℕ}

theorem Success.replace (h : Success m n k r a c G)
    (e : listPoly (retained m k a) ∣ G - H) : Success m n k r a c H :=
  ⟨h.1,h.2.1,h.2.2.replace (fun _ hd => (powers_primePow hd).pos) e⟩

theorem Witness.replace {f : Bits n} (h : Witness n k r P V G f)
    (e : V ∣ G - H) : Witness n k r P V H f := by
  have he := mul_dvd_mul_left P e
  rw [mul_sub] at he
  exact ⟨h.1,h.2.1,by simpa only [sub_add_sub_cancel] using dvd_add h.2.2 he⟩

theorem witnesses_congr (e : listPoly (retained m k a) ∣ G - H) :
    witnesses m n k r a G = witnesses m n k r a H := by
  ext f
  simp only [witnesses,mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.replace e,fun h => h.replace (by simpa using dvd_neg.mpr e)⟩

theorem list_dvd (hst : s ⊆ t) : listPoly s ∣ listPoly t :=
  prod_dvd_prod_of_subset s t (fun d => cyclotomic d ℤ) hst

theorem Feasible.reduce (h : Feasible n r P (listPoly t) G c) (hst : s ⊆ t) :
    Feasible n r P (listPoly s) G c := by
  obtain ⟨⟨⟨Q,hq,hb⟩,hr⟩,w,hw,hg⟩ := h
  have e := list_dvd hst
  exact ⟨⟨⟨Q,hq,(Polynomial.map_dvd _ e).trans hb⟩,fun he => e.trans (hr he)⟩,w,hw,
    (Polynomial.map_dvd _ (mul_dvd_mul_left P e)).trans hg⟩

theorem retained_anti (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) :
    retained m k b ⊆ retained m k a := by
  intro d hd
  rw [mem_retained hm (ha.trans_le hab)] at hd
  exact (mem_retained hm ha).mpr ⟨hd.1,(mul_le_mul_of_nonneg_right hab
    (scale_pos hm).le).trans hd.2⟩

theorem Success.coarsen (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (h : Success m n k r a c G) : Success m n k r b c G :=
  ⟨h.1,h.2.1,h.2.2.reduce (retained_anti hm ha hab)⟩

theorem Box.coarsen (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (h : Box m n k r a c) : Box m n k r b c :=
  ⟨_,h.choose_spec.coarsen hm ha hab⟩

end
end Arithmetic
