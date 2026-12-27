import XII.Fold

/-! Class form of the test with a single real image and exact integer generators. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {r : Bool} {V H G R : ℤ[X]} {W : ℝ[X]} {c : ℝ}

theorem Range.mod_ne (h : Range n k) : modulus n k ≠ 1 := by
  intro hu
  have he := eval_eq_zero_of_dvd_of_eval_eq_zero h.at_one (x := 1) (by
    simp [zero_pow h.pos.ne'])
  rw [hu,eval_one] at he
  exact one_ne_zero he

theorem Range.reduced (h : Range n k) (R : ℤ[X]) :
    (R %ₘ modulus n k).natDegree < (modulus n k).natDegree :=
  natDegree_modByMonic_lt R h.monic h.mod_ne

theorem Range.difference (h : Range n k) (R : ℤ[X]) :
    modulus n k ∣ R - R %ₘ modulus n k := by
  rw [modByMonic_eq_sub_mul_div _ h.monic,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem independent_ext (he : Even n) (hV : V.natDegree < n) (hH : H.natDegree < n)
    (hv : Meets r n k V.coeff) (hh : Meets r n k H.coeff)
    (hi : ∀ i < independent n r, V.coeff i = H.coeff i) : V = H := by
  ext i
  by_cases hu : i < n
  · by_cases hf : i < independent n r
    · exact hi _ hf
    have hr : r = true := by cases r <;> simp [independent] at hf ⊢; omega
    have hx : n-1-i < independent n r := by
      rw [independent,if_pos hr] at hf ⊢
      rw [Nat.even_iff] at he
      omega
    have hv' := hv hr _ (by omega : n-1-i < n)
    have hh' := hh hr _ (by omega : n-1-i < n)
    rw [show n-1-(n-1-i)=i by omega] at hv' hh'
    rw [hv',hh',hi _ hx]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : V.natDegree < i),
    coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i)]

theorem OddWord.represent (hh : OddWord n k r H) (h : Guards n k) :
    ∃ V : ℤ[X], V.natDegree < independent n r ∧ H = shift n k r V := by
  let V := wordPoly ℤ (independent n r) (fun i => (H.coeff i-1)/2)
  have hv : V.natDegree < independent n r :=
    (word_degree _ _).trans_lt (by have := h.independent_pos r; omega)
  refine ⟨V,hv,independent_ext h.even hh.grade (shift_degree hv _) hh.mirror
    (shift_mirror hv _) ?_⟩
  intro i hi
  have ht := (hh.odd _ (hi.trans_le (independent_le n r))).sub_odd odd_one
  rw [shift_first hv hi,show V = _ from rfl,word_coeff _ hi,Int.mul_ediv_cancel' (even_iff_two_dvd.mp ht)]
  ring

theorem Range.fold_class (h : Range n k) (hv : V.natDegree < n) (hg : G.natDegree < n)
    (hd : modulus n k ∣ V - G) (r : Bool) :
    modulus n k ∣ fold n k r V - fold n k r G := by
  have ht : (V-G).natDegree ≤ n-1 := (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  rw [← fold_sub,fold]
  split
  · exact dvd_add hd (turn_dvd h.reciprocal ht hd k)
  exact hd

/-- The first deg F integer generators suffice, also for folded columns. -/
def Coset (n k : ℕ) (r : Bool) (R : ℤ[X]) : Prop :=
  ∃ V : ℤ[X], V.natDegree < (modulus n k).natDegree ∧
    R %ₘ modulus n k = shift n k r V %ₘ modulus n k

theorem coset_iff (h : Guards n k) :
    Coset n k r R ↔ ∃ H, OddWord n k r H ∧ R %ₘ modulus n k = H %ₘ modulus n k := by
  constructor
  · rintro ⟨V,hv,he⟩
    exact ⟨_,shift_odd (hv.trans_le (h.independent_ge _)) h.even _,he⟩
  rintro ⟨H,hh,he⟩
  obtain ⟨V,hv,rfl⟩ := hh.represent h
  have hd := h.reduced V
  have hf := h.fold_class (hv.trans_le (independent_le _ _)) (hd.trans h.mod_short)
    (h.difference V) r
  refine ⟨_,hd,he.trans ((mod_eq_iff h.monic).mpr ?_)⟩
  rw [shift,shift,add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_of_dvd_right hf _

theorem Range.order_class (h : Range n k) (he : R %ₘ modulus n k = H %ₘ modulus n k) :
    (X-1)^k ∣ R ↔ (X-1)^k ∣ H := by
  have hd := h.at_one.trans ((mod_eq_iff h.monic).mp he)
  exact ⟨fun hr => (dvd_sub_right hr).mp hd,fun hh => (dvd_sub_left hh).mp hd⟩

def RealImage (n k : ℕ) (c : ℝ) (R : ℤ[X]) : Prop :=
  ∃ W : ℝ[X], W.natDegree < n ∧ (∀ i < n, |W.coeff i| ≤ c) ∧
    W %ₘ (modulus n k).map toReal = (R %ₘ modulus n k).map toReal

theorem class_test (h : Guards n k) :
    Test n k r c ↔ ∃ R : ℤ[X], R.natDegree < (modulus n k).natDegree ∧
      Coset n k r R ∧ (X-1)^k ∣ R ∧ RealImage n k c R := by
  constructor
  · rintro ⟨H,W,hc,hm⟩
    have he := ((mod_eq_iff h.monic).mpr (h.difference H)).symm
    refine ⟨_,h.reduced H,(coset_iff h).mpr ⟨H,⟨hc.gradeZ,hc.odd,hm⟩,he⟩,
      (h.order_class he).mpr hc.order,W,hc.gradeR,hc.box,?_⟩
    rw [he]
    exact hc.remainder h.toRange
  rintro ⟨R,_,hr,ho,W,hw,hb,he⟩
  obtain ⟨H,hh,he'⟩ := (coset_iff h).mp hr
  refine ⟨H,W,⟨hh.grade,hw,hh.odd,(h.order_class he').mp ho,hb,?_⟩,hh.mirror⟩
  rwa [he',map_modByMonic toReal h.monic,mod_eq_iff (h.monic.map _)] at he

end
end XII
