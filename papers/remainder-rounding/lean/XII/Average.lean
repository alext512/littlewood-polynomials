import XII.Promotion
import Arithmetic.Symmetrize

/-! Grade n−1 averaging preserves a requested class even when W lacks reflection. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k t : ℕ} {c : ℝ} {H A D P : ℤ[X]} {W : ℝ[X]}

def average (n k : ℕ) (W : ℝ[X]) : ℝ[X] :=
  C (2:ℝ)⁻¹ * (W + turn k (n-1) W)

theorem avg_degree (hw : W.natDegree < n) (k : ℕ) : (average n k W).natDegree < n := by
  have ht := turn_le k (show W.natDegree ≤ n-1 by omega)
  exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_add_le _ _).trans_lt (max_lt hw (by omega)))

theorem avg_box (hw : ∀ i < n, |W.coeff i| ≤ c) (k : ℕ) :
    ∀ i < n, |(average n k W).coeff i| ≤ c := by
  intro i hi
  rw [average,coeff_C_mul,coeff_add,turn_coeff,revAt_le (by omega),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  have he := abs_add_le (W.coeff i) ((-1:ℝ)^k * W.coeff (n-1-i))
  rw [abs_mul,abs_neg_one_pow,one_mul] at he
  linarith [hw i hi,hw (n-1-i) (by omega)]

theorem avg_reflection (W : ℝ[X]) (n k : ℕ) :
    F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) (average n k W).coeff := by
  have ht : turn k (n-1) (average n k W) = average n k W := by
    rw [average,turn_scale,turn_add,turn_turn,add_comm]
  intro j hj
  have he := congrArg (fun T : ℝ[X] => T.coeff (n-1-j)) ht.symm
  dsimp only at he
  rw [turn_coeff,revAt_le (by omega),show n-1-(n-1-j) = j by omega] at he
  push_cast
  exact he

theorem avg_agree (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^t) * P)
    (hw : W.natDegree < n) (ha : A.natDegree < n)
    (he : 2*D = A + turn k (n-1) A) (hd : P.map toReal ∣ W - A.map toReal) :
    P.map toReal ∣ average n k W - D.map toReal := by
  have ht : (P.map toReal).reverse = C ((-1:ℝ)^t) * P.map toReal := by
    rw [reverse_map_monic hp,hr,Polynomial.map_mul,map_C,_root_.map_pow,
      _root_.map_neg,_root_.map_one]
  have hw' : (W-A.map toReal).natDegree ≤ n-1 := by
    have := natDegree_map_le (f:=toReal) (p:=A)
    exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  have hs := dvd_mul_of_dvd_right (dvd_add hd (turn_dvd ht hw' hd k)) (C (2:ℝ)⁻¹)
  have he' := congrArg (Polynomial.map toReal) he
  rw [Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_add,turn_map] at he'
  rw [turn_sub] at hs
  convert hs using 1
  unfold average
  have hh : C (2:ℝ)⁻¹ * (2:ℝ[X]) = 1 := by
    rw [← _root_.map_ofNat C 2,← _root_.map_mul,inv_mul_cancel₀ (by norm_num),C_1]
  linear_combination -C (2:ℝ)⁻¹ * he' + D.map toReal * hh

theorem Common.symmetrize (h : Common n k H W c) (hr : Range n k)
    (hm : Mirror n k H.coeff) :
    Common n k H (average n k W) c ∧
      F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) (average n k W).coeff := by
  have hg := h.gradeZ
  have ht := (turn_fixed_iff hr.npos (by omega : H.natDegree ≤ n-1)).mpr hm
  exact ⟨⟨hg,avg_degree h.gradeR _,h.odd,h.order,avg_box h.box _,
    avg_agree hr.monic hr.reciprocal h.gradeR hg (by rw [ht,two_mul]) h.agree⟩,
    avg_reflection W n k⟩

theorem Guards.prepare_fixed (h : Guards n k) (hc : Common n k H W (1-slack n k))
    (hm : Mirror n k H.coeff) :
    ∃ A V, Prepared n k H A V ∧ Mirror n k A.coeff ∧
      F167.reflects n (((-1:ℤ)^k:ℤ):ℝ) V.coeff := by
  obtain ⟨A,V,ha,hf⟩ := h.prepare hc
  have hg := hc.gradeZ
  have hr := (turn_fixed_iff h.npos (by omega : H.natDegree ≤ n-1)).mpr hm
  have hl : A.natDegree ≤ n-1 := by have := ha.gradeZ; omega
  obtain ⟨D,hd,hs⟩ := average_four h.reciprocal (by omega) hl hr hf
  have he := average_le hl hd
  have hp : (enlarged n k).reverse = C ((-1:ℤ)^(k+1)) * enlarged n k := by
    rw [enlarged,h.support.finite_product,F167.layers_reverse (mem_Icc.mp h.one_mem).2,raised_one]
  refine ⟨D,average n k V,⟨by omega,avg_degree ha.gradeR _,hs,⟨?_,?_⟩,avg_box ha.box _,
    avg_agree h.monic_enlarged hp ha.gradeR ha.gradeZ hd ha.agree⟩,
    (turn_fixed_iff h.npos he).mp (average_fixed hd),avg_reflection _ _ _⟩
  · exact order_of_shift h.toRange hc.order ((dvd_mul_left _ _).trans hs)
  exact average_exact hl ha.exact.1 ha.exact.2 hd

end
end XII
