import Arithmetic.Reciprocal

/-! Odd integral lift in the correct grade with prescribed class and flag. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {l k n : ℕ} {P V G H : ℤ[X]} {s : Finset ℕ} {r : Bool}

theorem binary_rep (Q : (ZMod 2)[X]) (hl : Q.natDegree ≤ l) :
    ∃ B : ℤ[X], B.natDegree ≤ l ∧ B.map modTwo = Q := by
  let w : ℕ → ℤ := fun i => (Q.coeff i).val
  refine ⟨wordPoly ℤ (l+1) w, by simpa using word_degree (l+1) w,?_⟩
  rw [word_map]
  have hw : (fun i => modTwo (w i)) = Q.coeff := by
    funext i
    simp [modTwo,w]
  rw [hw]
  exact word_of_coeff (by omega) (by simpa)

theorem Parity.rep (hn : 0 < n) (hp : P.Monic) (hv : V.Monic)
    (hl : P.natDegree + V.natDegree ≤ n-1) (h : Parity n P V G) :
    ∃ A : ℤ[X], A.natDegree ≤ n-1-P.natDegree ∧ V ∣ G - A ∧
      (P*A).map modTwo = ones (ZMod 2) n := by
  obtain ⟨Q,hq,hV⟩ := h
  obtain ⟨hz,hd⟩ := ones_exact (ZMod 2) hn
  rw [hq] at hz hd
  rw [natDegree_mul (hp.map modTwo).ne_zero (right_ne_zero_of_mul hz),hp.natDegree_map] at hd
  obtain ⟨W,hw,he⟩ := binary_rep Q (l := n-1-P.natDegree) (by omega)
  refine ⟨W + (G-W) %ₘ V,(natDegree_add_le _ _).trans (max_le hw
    ((natDegree_modByMonic_le _ hv).trans (by omega))),?_,?_⟩
  · rw [← sub_sub,modByMonic_eq_sub_mul_div _ hv,sub_sub_cancel]
    exact dvd_mul_right _ _
  · rw [Polynomial.map_mul,Polynomial.map_add,map_modByMonic modTwo hv,Polynomial.map_sub,
      he,(modByMonic_eq_zero_iff_dvd (hv.map modTwo)).mpr hV,add_zero,hq]

/-- The lift has odd coefficients at every index, including any center. -/
def Lift (n k : ℕ) (r : Bool) (P V G H : ℤ[X]) : Prop :=
  H.natDegree ≤ n-1 ∧ H.map modTwo = ones (ZMod 2) n ∧
    P * V ∣ H - P * G ∧ (r = true → turn k (n-1) H = H)

theorem Lift.dvd (h : Lift n k r P V G H) : P ∣ H := by
  have he := (dvd_mul_right P V).trans h.2.2.1
  simpa only [sub_add_cancel] using dvd_add he (dvd_mul_right P G)

theorem Lift.meets (hn : 0 < n) (h : Lift n k r P V G H) : Meets r n k H.coeff :=
  fun hr => (turn_fixed_iff hn h.1).mp (h.2.2.2 hr)

theorem Lift.odd (h : Lift n k r P V G H) {j : ℕ} (hj : j < n) : Odd (H.coeff j) := by
  have e : modTwo (H.coeff j) = 1 := by
    rw [← coeff_map,h.2.1,← word_const,word_coeff _ hj]
  have ne : modTwo (H.coeff j) ≠ 0 := by rw [e]; exact one_ne_zero
  rw [← Int.not_even_iff_odd,even_iff_two_dvd]
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ne

theorem Admissible.lift (hn : 0 < n) (hp : P.Monic)
    (hrev : P.reverse = C ((-1:ℤ)^k) * P) (hs : ∀ i ∈ s, IsPrimePow i)
    (hl : P.natDegree + (listPoly s).natDegree ≤ n-1)
    (ha : Admissible n r P (listPoly s) G) :
    ∃ H, Lift n k r P (listPoly s) G H := by
  obtain ⟨A,hA,hG,he⟩ := ha.1.rep hn hp (list_monic s) hl
  have aux (B : ℤ[X]) (hb : B.natDegree ≤ n-1-P.natDegree)
      (hg : listPoly s ∣ G-B) (hw : (P*B).map modTwo = ones (ZMod 2) n)
      (hr : r = true → reflect (n-1-P.natDegree) B = B) :
      Lift n k r P (listPoly s) G (P*B) := by
    refine ⟨natDegree_mul_le.trans (by omega),hw,?_,fun h => ?_⟩
    · rw [← mul_sub]
      exact mul_dvd_mul_left _ (by simpa using dvd_neg.mpr hg)
    · rw [turn_mul hrev (by omega) hb,hr h]
  by_cases hr : r = true
  · have hs' : ∀ i ∈ s, 0 < i := fun i hi => (hs i hi).pos
    have hc := (classMirror_congr hs' hG).mp (ha.2 hr)
    have hpar : (A - reflect (n-1-P.natDegree) A).map modTwo = 0 := by
      apply mul_left_cancel₀ (hp.map modTwo).ne_zero
      rw [← Polynomial.map_mul,mul_sub,← turn_mul hrev (by omega) hA,
        Polynomial.map_sub,turn_map,he,turn_ones,sub_self,mul_zero]
    obtain ⟨B,hb,hbA,hab,hsym⟩ := repair_reflection (list_monic s) (reverse_list s hs)
      (by omega) hA (hc.dvd_diff hs' hA) hpar
    have hg : listPoly s ∣ G-B := by simpa using dvd_add hG hab
    refine ⟨_,aux B hb hg ?_ (fun _ => hsym)⟩
    rwa [Polynomial.map_mul,hbA,← Polynomial.map_mul]
  · exact ⟨_,aux A hA hG he (fun h => (hr h).elim)⟩

end
end Arithmetic
