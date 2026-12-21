import Arithmetic.Lift

/-! The binary representative of the quotient has unforced reciprocity
over the integers, even for an unrestricted request. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {l k n : ℕ} {P Q W : ℤ[X]}

def BinaryCoeffs (W : ℤ[X]) : Prop := ∀ j, W.coeff j = 0 ∨ W.coeff j = 1

theorem binary_rep_exact (F : (ZMod 2)[X]) (hl : F.natDegree ≤ l) :
    ∃ B : ℤ[X], B.natDegree ≤ l ∧ B.map modTwo = F ∧ BinaryCoeffs B := by
  let w : ℕ → ℤ := fun i => (F.coeff i).val
  have hb : (wordPoly ℤ (l+1) w).natDegree ≤ l := by simpa using word_degree (l+1) w
  refine ⟨wordPoly ℤ (l+1) w,hb,?_,?_⟩
  · rw [word_map]
    have hw : (fun i => modTwo (w i)) = F.coeff := by
      funext i
      simp [modTwo,w]
    rw [hw]
    exact word_of_coeff (by omega) (by simpa)
  · intro j
    by_cases hj : j < l+1
    · rw [word_coeff _ hj]
      have hv := (F.coeff j).val_lt
      unfold w
      omega
    · exact Or.inl (coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)))

theorem BinaryCoeffs.fixed (h : BinaryCoeffs W)
    (he : (reflect l W).map modTwo = W.map modTwo) : reflect l W = W := by
  ext i
  have hc := congrArg (·.coeff i) he
  dsimp only at hc
  rw [coeff_map,coeff_reflect,coeff_map] at hc
  rw [coeff_reflect]
  rcases h (revAt l i) with h1|h1 <;> rcases h i with h2|h2 <;> simp [h1,h2] at hc ⊢

theorem binary_palindrome (hp : P.Monic) (hr : P.reverse = C ((-1:ℤ)^k) * P)
    (hl : P.natDegree ≤ n-1) (hw : W.natDegree ≤ n-1-P.natDegree) (hb : BinaryCoeffs W)
    (he : (P*W).map modTwo = ones (ZMod 2) n) :
    reflect (n-1-P.natDegree) W = W := by
  apply hb.fixed
  apply mul_left_cancel₀ (hp.map modTwo).ne_zero
  rw [← Polynomial.map_mul,← Polynomial.map_mul,← turn_mul hr hl hw,
    turn_map,he,turn_ones]

theorem parity_half (hq : Q.natDegree ≤ l) (hw : W.natDegree ≤ l)
    (he : Q.map modTwo = W.map modTwo) :
    ∃ A : ℤ[X], A.natDegree ≤ l ∧ Q = W + 2*A := by
  have he' : (Q-W).map modTwo = 0 := by rw [Polynomial.map_sub,he,sub_self]
  have hd : (2:ℤ[X]) ∣ Q-W := by
    rw [← _root_.map_ofNat C 2,C_dvd_iff_dvd_coeff]
    intro i
    have hc : modTwo ((Q-W).coeff i) = 0 := by rw [← coeff_map,he',coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hc
  obtain ⟨A,hA⟩ := hd
  refine ⟨A,?_,by rw [← hA,add_sub_cancel]⟩
  by_cases hz : A = 0
  · simp [hz]
  have hb := (natDegree_sub_le Q W).trans (max_le hq hw)
  rwa [hA,natDegree_mul (by norm_num : (2:ℤ[X]) ≠ 0) hz,natDegree_ofNat,zero_add] at hb

theorem half_fixed {A : ℤ[X]} (h : reflect l (W+2*A) = W+2*A)
    (he : reflect l W = W) : reflect l A = A := by
  rw [reflect_add,he,add_right_inj,← _root_.map_ofNat C 2,reflect_C_mul] at h
  exact mul_left_cancel₀ (by simp : C (2:ℤ) ≠ 0) h

end
end Arithmetic
