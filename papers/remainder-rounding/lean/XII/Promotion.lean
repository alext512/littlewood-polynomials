import XII.Targets
import XII.Correction
import Arithmetic.TopChoice

/-! Choose the nonzero derivative by adjacent translates, then match the enlarged modulus. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {p q : ℤ[X]} {H A : ℤ[X]} {W V : ℝ[X]}

theorem Range.four_exact (h : Range n k) :
    ¬ (X-1)^(k+1) ∣ 4 * modulus n k := by
  have hx : (X-1 : ℤ[X]) ≠ 0 := by simpa using (monic_X_sub_C (1:ℤ)).ne_zero
  rw [h.form,pow_succ,mul_left_comm 4,mul_dvd_mul_iff_left (pow_ne_zero _ hx)]
  intro hu
  have e := eval_eq_zero_of_dvd_of_eval_eq_zero hu (x := 1) (by simp)
  have := gain_pos n k
  rw [eval_mul,eval_ofNat,eval_tail] at e
  exact (by positivity : 0 < (4:ℤ) * gain n k).ne' e

theorem odd_of_even_shift (ho : ∀ i < n, Odd (H.coeff i)) (hd : 2*q ∣ A-H) :
    ∀ i < n, Odd (A.coeff i) := by
  obtain ⟨B,hB⟩ := hd
  rw [mul_assoc,sub_eq_iff_eq_add',add_comm] at hB
  intro i hi
  rw [hB,coeff_add,coeff_ofNat_mul,add_comm]
  exact (ho i hi).add_even (even_two.mul_right _)

theorem order_of_shift (hr : Range n k) (ho : (X-1)^k ∣ H)
    (hd : modulus n k ∣ A-H) : (X-1)^k ∣ A :=
  (dvd_sub_left ho).mp (hr.at_one.trans hd)

/-- A prepared pair with the enlarged remainder. The original class is unchanged. -/
structure Prepared (n k : ℕ) (H A : ℤ[X]) (V : ℝ[X]) : Prop where
  gradeZ : A.natDegree < n
  gradeR : V.natDegree < n
  same : 2 * modulus n k ∣ A-H
  exact : OrderEq k A
  box : ∀ i < n, |V.coeff i| ≤ 1 - halfSlack n k
  agree : (enlarged n k).map toReal ∣ V - A.map toReal

theorem Prepared.mod_dvd (h : Prepared n k H A V) : modulus n k ∣ A-H :=
  (dvd_mul_left _ _).trans h.same

theorem Guards.prepare (h : Guards n k) (hc : Common n k H W (1-slack n k)) :
    ∃ A V, Prepared n k H A V ∧ 4 * modulus n k ∣ A-H := by
  obtain ⟨T,hT⟩ := hc.agree
  obtain ⟨z,hz,he⟩ := choose_adjacent h.four_exact H (eval 1 T)
  obtain ⟨U,hu,hd,hb⟩ := h.increment _ hz
  let A := H + 4*modulus n k*C z
  let V := W + (modulus n k).map toReal * U
  have ha : 4 * modulus n k ∣ A-H := by
    dsimp [A]
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hs : 2 * modulus n k ∣ A-H :=
    (mul_dvd_mul_right (show (2:ℤ[X]) ∣ 4 from ⟨2,by norm_num⟩) _).trans ha
  refine ⟨A,V,⟨?_,?_,hs,⟨order_of_shift h.toRange hc.order
    ((dvd_mul_left _ _).trans hs),he⟩,?_,?_⟩,ha⟩
  · have hh : (4*modulus n k).natDegree ≤ (modulus n k).natDegree := by
      exact natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add])
    exact (natDegree_add_le _ _).trans_lt (max_lt hc.gradeZ
      ((natDegree_mul_C_le _ _).trans_lt (hh.trans_lt h.mod_short)))
  · exact (natDegree_add_le _ _).trans_lt (max_lt hc.gradeR hd)
  · intro i hi
    rw [show V = _ from rfl,coeff_add]
    refine (abs_add_le _ _).trans ?_
    have ht := hc.box i hi
    unfold slack at ht
    linarith [hb i]
  · have hdv : (X-1:ℝ[X]) ∣ T+U-4*C (z:ℝ) := by
      rw [← C_1,dvd_iff_isRoot,IsRoot.def,eval_sub,eval_add,eval_mul,eval_ofNat,eval_C,hu]
      ring
    rw [h.enlarged_eq,Polynomial.map_mul,Polynomial.map_sub,map_X,Polynomial.map_one]
    dsimp [A,V]
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_ofNat,map_C,
      show toReal z = (z:ℝ) from rfl]
    convert mul_dvd_mul_right hdv ((modulus n k).map toReal) using 1
    linear_combination hT

end
end XII
