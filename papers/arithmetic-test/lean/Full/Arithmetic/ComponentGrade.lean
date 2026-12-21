import Arithmetic.VectorLift

/-! Division by the other components changes the reversal grade by
exactly their degree. Both multiplication and the inverse are integral. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {l p : ℕ} {s : Finset ℕ} {V W G B : ℤ[X]} {r : Bool}

theorem divide (hv : V.Monic) (hc : IsCoprime V W) (G : ℤ[X]) :
    ∃ B, B.natDegree ≤ V.natDegree ∧ V ∣ G - W*B := by
  obtain ⟨A,U,he⟩ := hc
  refine ⟨(U*G) %ₘ V,natDegree_modByMonic_le _ hv, A*G+W*((U*G) /ₘ V),?_⟩
  rw [modByMonic_eq_sub_mul_div _ hv]
  linear_combination -G*he

theorem transport (hw : W.reverse = W) (hl : W.natDegree ≤ l)
    (hb : B.natDegree ≤ l - W.natDegree) :
    reflect l (W*B) = W * reflect (l-W.natDegree) B := by
  have he := reflect_mul W B (le_refl W.natDegree) hb
  rwa [Nat.add_sub_of_le hl,← reverse,hw] at he

theorem invariant_iff (hs : ∀ i ∈ s, 0 < i) (hg : G.natDegree ≤ l) :
    ClassMirror (listPoly s) G l ↔ listPoly s ∣ G - reflect l G := by
  refine ⟨fun h => h.dvd_diff hs hg,fun h => (classMirror_iff hs).mpr ?_⟩
  intro d hd z hz
  have he := (list_dvd_iff hs _).mp h _ hd z hz
  rwa [_root_.map_sub,eval_reflect (hz.ne_zero (hs d hd).ne') hg,sub_eq_zero] at he

theorem grade_change (hs : ∀ i ∈ s, 0 < i) (hc : IsCoprime (listPoly s) W)
    (hw : W.reverse = W) (hl : W.natDegree ≤ l)
    (hb : B.natDegree ≤ l - W.natDegree) (he : listPoly s ∣ G - W*B) :
    ClassMirror (listPoly s) G l ↔ ClassMirror (listPoly s) B (l - W.natDegree) := by
  have hd : (W*B).natDegree ≤ l := natDegree_mul_le.trans (by omega)
  rw [classMirror_congr hs he,invariant_iff hs hd,invariant_iff hs hb,
    transport hw hl hb,← mul_sub]
  exact ⟨hc.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h W⟩

theorem Complete.single (hs : Complete s) (hp : p ∈ s.image Nat.minFac)
    (hl : (listPoly s).natDegree ≤ l) (G : ℤ[X]) (r : Bool)
    (hg : r = true → ClassMirror (listPoly (part s p)) G l) :
    ∃ B, B.natDegree ≤ l ∧ listPoly (part s p) ∣ G - B ∧
      listPoly (other s p) ∣ B ∧ (r = true → reflect l B = B) := by
  let V := listPoly (part s p)
  let W := listPoly (other s p)
  have hc : IsCoprime V W := coprime hs.power p
  have hj := (hs.power _ (largestPower_mem hp).1).pos
  have hr : W.reverse = W := reverse_list _ fun _ hd => hs.power _ (mem_filter.mp hd).1
  have hd : V.natDegree + W.natDegree ≤ l := by
    rwa [split s p,natDegree_mul (list_monic _).ne_zero (list_monic _).ne_zero] at hl
  obtain ⟨B,hb,he⟩ := divide (list_monic _) hc G
  have hw : W.natDegree ≤ l := by omega
  have hv : V.natDegree ≤ l-W.natDegree := by omega
  have hpos : ∀ i ∈ part s p, 0 < i := fun i hi => (hs.power _ (mem_filter.mp hi).1).pos
  have hh (h : r = true) := (grade_change hpos hc hr hw (hb.trans hv) he).mp (hg h)
  have heq : V = ones ℤ (largestPower s p) := hs.product hp
  change r = true → ClassMirror V B _ at hh
  rw [heq,(ones_exact ℤ hj).2] at hv
  rw [heq] at hh
  obtain ⟨A,ha,hA,hf⟩ := one_component hj hv B r hh
  rw [← heq] at hA
  refine ⟨W*A,natDegree_mul_le.trans (by omega),?_,dvd_mul_right _ _,fun h => ?_⟩
  · have ht := dvd_add he (dvd_mul_of_dvd_right hA W)
    rw [mul_sub,sub_add_sub_cancel] at ht
    exact ht
  · rw [transport hr hw ha,hf h]

end
end Arithmetic.Component
