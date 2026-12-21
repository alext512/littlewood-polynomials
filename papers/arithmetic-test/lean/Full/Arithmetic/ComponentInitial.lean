import Arithmetic.ComponentAssembly
import Arithmetic.InitialLift
import Arithmetic.Symmetrize

/-! The Chinese remainder construction of (26), starting directly from
(5) and (6). The inverse before the half-class lift is integral. -/
namespace Arithmetic.Component
open Finset Polynomial
noncomputable section

variable {l n k : ℕ} {P W A G : ℤ[X]} {s : Finset ℕ} {r : Bool}

theorem half_mirror (hs : ∀ i ∈ s, 0 < i)
    (hq : (W+2*A).natDegree ≤ l) (ha : A.natDegree ≤ l)
    (he : reflect l W = W) (hg : ClassMirror (listPoly s) (W+2*A) l) :
    ClassMirror (listPoly s) A l := by
  apply (invariant_iff hs ha).mpr
  apply monic_dvd_twice (list_monic s)
  have h := hg.dvd_diff hs hq
  rw [reflect_add,he,add_sub_add_left_eq_sub,← _root_.map_ofNat C 2,reflect_C_mul,← mul_sub] at h
  simpa using h

theorem twenty_six (hn : 0 < n) (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (hs : Complete s) (hl : P.natDegree + (listPoly s).natDegree ≤ n-1)
    (ha : Admissible n r P (listPoly s) G) :
    ∃ W A, Initial n k r P (listPoly s) G W A := by
  obtain ⟨Q,hq,hG,he⟩ := ha.1.rep hn hp (list_monic s) hl
  obtain ⟨W,hw,hw',hb⟩ := binary_rep_exact (Q.map modTwo) (natDegree_map_le.trans hq)
  have he' : (P*W).map modTwo = ones (ZMod 2) n := by
    rw [Polynomial.map_mul,hw',← Polynomial.map_mul,he]
  have hwf := binary_palindrome hp hr (by omega) hw hb he'
  have hu := he'
  rw [Polynomial.map_mul] at hu
  obtain ⟨A,hA,rfl⟩ := parity_half hq hw hw'.symm
  have hpos : ∀ i ∈ s, 0 < i := fun i hi => (hs.power i hi).pos
  have hf (h : r = true) : ClassMirror (listPoly s) A (n-1-P.natDegree) :=
    half_mirror hpos hq hA hwf ((classMirror_congr hpos hG).mp (ha.2 h))
  obtain ⟨B,hB,hAB,hreq,ht⟩ := hs.lift (by omega) A r hf
  have hgb : listPoly s ∣ G - (W+2*B) := by
    convert dvd_add hG (dvd_mul_of_dvd_left hAB 2) using 1
    ring
  have hd : (2*B).natDegree ≤ n-1-P.natDegree := by
    exact natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add]; exact hB)
  have hd' := (natDegree_add_le _ _).trans (max_le hw hd)
  refine ⟨W,B,hw,hb,hu,hwf,hB,?_,hreq,ht,?_,?_,?_,?_⟩
  · rwa [sub_sub]
  · exact natDegree_mul_le.trans (by omega)
  · rw [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul]
    have h2 : (2:ℤ[X]).map modTwo = 0 := by
      rw [← _root_.map_ofNat C 2,map_C,show modTwo 2 = 0 by decide,_root_.map_zero]
    rw [h2,zero_mul,add_zero,hu]
  · rw [← mul_sub]
    exact mul_dvd_mul_left _ (by simpa using dvd_neg.mpr hgb)
  · intro h
    rw [turn_mul hr (by omega) hd',reflect_add,hwf,← _root_.map_ofNat C 2,reflect_C_mul,hreq h]

end
end Arithmetic.Component
