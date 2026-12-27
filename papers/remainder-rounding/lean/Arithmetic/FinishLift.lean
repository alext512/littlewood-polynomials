import Arithmetic.TopKernel

namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n k : ℕ} {a : ℝ} {H H₀ : ℤ[X]} {W W₀ : ℝ[X]} {s : Finset ℕ}
variable {r : Bool} {G : ℤ[X]}

theorem top_match {D : ℤ[X]} {B Q : ℝ[X]} (z : ℤ)
    (he : W - H.map toReal = D.map toReal * Q)
    (hb : (X-1)*D.map toReal ∣ B - D.map toReal * C (4*(z:ℝ) - eval 1 Q)) :
    (X-1)*D.map toReal ∣ W+B - (H+4*D*C z).map toReal := by
  have hc : (X-1) ∣ Q - C (eval 1 Q) := by
    rw [← C_1,dvd_iff_isRoot,IsRoot,eval_sub,eval_C,sub_self]
  have hw := mul_dvd_mul_right hc (D.map toReal)
  convert dvd_add hw hb using 1
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_ofNat,
    map_C,_root_.map_sub,_root_.map_mul,_root_.map_ofNat,show toReal z = (z:ℝ) from rfl]
  linear_combination he

theorem Aligned.finish (hm : Space m) (hn : InBlock m n) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (h : Aligned m n k s H W) :
    ∃ H' : ℤ[X], ∃ W' : ℝ[X], H'.natDegree < n ∧ W'.natDegree < n ∧
      4 * pad m k s ∣ H' - H ∧ ¬(X-1)^(k+1) ∣ H' ∧
      (∀ j, |W'.coeff j - W.coeff j| ≤ delta m a / 4) ∧
      (X-1) * (pad m k s).map toReal ∣ W' - H'.map toReal := by
  obtain ⟨Q,hQ⟩ := h.2.2
  obtain ⟨z,hz,he⟩ := choose_adjacent (pad_exact hm.room hk ha hs ht) H (eval 1 Q)
  obtain ⟨B,hB,hb,hc⟩ := top_real hm hn hk ha hs ht hz
  refine ⟨H + 4*pad m k s*C z,W+B,?_,(natDegree_add_le _ _).trans_lt (max_lt h.2.1 hB),
    ?_,he,?_,top_match z hQ hc⟩
  · have hd := pad_degree hm.room hk ht
    have := hm.room.2.2.trans hn.1
    refine (natDegree_add_le _ _).trans_lt (max_lt h.1 ?_)
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C,add_zero]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_ofNat,zero_add]
    omega
  · rw [add_sub_cancel_left]; exact dvd_mul_right _ _
  · intro j
    rw [coeff_add,add_sub_cancel_left]
    exact hb j

/-- All arithmetic and real conditions before a possible last averaging
with signed reversal. The chosen integer word agrees with the initial
lift modulo four times the original modulus. -/
def Raw (m n k : ℕ) (a : ℝ) (H₀ H : ℤ[X]) (W : ℝ[X]) : Prop :=
  H.natDegree < n ∧ W.natDegree < n ∧
    4 * pad m k (retained m k a) ∣ H - H₀ ∧ ¬ (X-1)^(k+1) ∣ H ∧
    (∀ i, |W.coeff i| ≤ 1 - delta m a / 2) ∧
    (strongPoly m k).map toReal ∣ W - H.map toReal

theorem initial_alignment (hn : 0 < n)
    (hH : Lift n k r (orderPoly m k) (listPoly s) G H₀)
    {w : ℕ → ℝ} (hw : Realizes n (orderPoly m k) (listPoly s) G w) :
    Aligned m n k s H₀ (wordPoly ℝ n w) := by
  refine ⟨hH.1.trans_lt (by omega),(word_degree _ _).trans_lt (by omega),?_⟩
  have he := Polynomial.map_dvd toReal hH.2.2.1
  rw [Polynomial.map_sub] at he
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hw he

theorem Success.raw (hm : Space m) (hn : InBlock m n) (ha : Allowed m a)
    (h : Success m n k r a (1-margin m a) G)
    (hH : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G H₀) :
    ∃ H W, Raw m n k a H₀ H W := by
  obtain ⟨w,hw,hg⟩ := h.2.2.2
  have hi := initial_alignment hn.pos hH hg
  obtain ⟨A,B,hb,ha0,hw0⟩ := hi.fill hm hn h.2.1 ha
  have hs := retained_sub_extra (k := k) hm.ge ha.1
  obtain ⟨H,W,h1,h2,h3,h4,h5,h6⟩ := hb.finish hm hn h.2.1 ha hs (Finset.Subset.refl _)
  refine ⟨H,W,h1,h2,?_,h4,?_,?_⟩
  · have hd := (mul_dvd_mul_left 4 (pad_dvd m k hs)).trans h3
    simpa only [sub_add_sub_cancel] using dvd_add hd ha0
  · intro i
    have hu : |(wordPoly ℝ n w).coeff i| ≤ 1-margin m a := by
      by_cases he : i < n
      · rw [word_coeff _ he]; exact hw _ he
      rw [coeff_eq_zero_of_natDegree_lt (hi.2.1.trans_le (le_of_not_gt he)),abs_zero]
      exact (abs_nonneg _).trans (hw 0 hn.pos)
    have hh := abs_le.mp (h5 i)
    have h' := abs_le.mp (hw0 i)
    have h'' := abs_le.mp hu
    exact abs_le.mpr ⟨by linarith [delta_le_margin m a],by linarith [delta_le_margin m a]⟩
  · rw [strongPoly,tablePoly,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one]
    exact h6

end
end Arithmetic
