import Arithmetic.Grade

/-! A class invariant under reversal has an integral invariant lift, in any
sufficient grade. If its parity is invariant too, the lift can preserve that
specific parity. This uses a skew quotient and no coprime decomposition. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {l k n : ℕ} {P Q V G : ℤ[X]} {s : Finset ℕ}

theorem eval_reflect {z : ℂ} (hz : z ≠ 0) (h : Q.natDegree ≤ l) :
    aeval z (reflect l Q) = z^l * aeval z⁻¹ Q := by
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (algebraMap ℤ ℂ) z⁻¹ l Q h
  rw [invOf_eq_inv,inv_inv,inv_pow,← div_eq_mul_inv] at he
  rw [aeval_def,aeval_def,mul_comm]
  exact (div_eq_iff (pow_ne_zero _ hz)).mp he

theorem ClassMirror.dvd_diff (hs : ∀ i ∈ s, 0 < i) (h : ClassMirror (listPoly s) Q l)
    (hl : Q.natDegree ≤ l) : listPoly s ∣ Q - reflect l Q := by
  apply (list_dvd_iff hs _).mpr
  intro d hd z hz
  rw [map_sub,eval_reflect (hz.ne_zero (hs d hd).ne') hl,sub_eq_zero]
  exact (classMirror_iff hs).mp h d hd z hz

theorem skew_split (h : Q.natDegree ≤ l) (ha : reflect l Q = -Q)
    (he : Q.map modTwo = 0) :
    ∃ B : ℤ[X], B.natDegree ≤ l ∧ B.map modTwo = 0 ∧ Q = B - reflect l B := by
  let B := wordPoly ℤ (l+1) fun i => if i < l-i then Q.coeff i else 0
  have hb : B.natDegree ≤ l := by simpa using word_degree (l+1) (fun i =>
    if i < l-i then Q.coeff i else 0)
  have he' (i : ℕ) : modTwo (Q.coeff i) = 0 := by
    rw [← coeff_map,he,coeff_zero]
  refine ⟨B,hb,?_,?_⟩
  · ext i
    rw [coeff_map,coeff_zero]
    by_cases hi : i ≤ l
    · simp [B,word_coeff _ (show i < l+1 by omega),apply_ite modTwo,he']
    · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt (lt_of_not_ge hi)),map_zero]
  · ext i
    by_cases hi : i ≤ l
    · have hq : Q.coeff (l-i) = -Q.coeff i := by
        simpa only [coeff_reflect,revAt_le hi,coeff_neg] using congrArg (·.coeff i) ha
      rw [coeff_sub,coeff_reflect,revAt_le hi]
      change _ = (wordPoly ℤ (l+1) _).coeff _ - (wordPoly ℤ (l+1) _).coeff _
      rw [word_coeff _ (show i < l+1 by omega),word_coeff _ (show l-i < l+1 by omega),
        show l-(l-i) = i by omega]
      rcases lt_trichotomy i (l-i) with hlt | eq | hgt
      · rw [if_pos hlt,if_neg (not_lt.mpr hlt.le),sub_zero]
      · rw [if_neg (by omega),if_neg (by omega),sub_zero]
        rw [← eq] at hq
        omega
      · rw [if_neg (not_lt.mpr hgt.le),if_pos hgt,hq,zero_sub,neg_neg]
    · have hi' := lt_of_not_ge hi
      rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (h.trans_lt hi'),
        coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi'),
        coeff_eq_zero_of_natDegree_lt ((reflect_le hb).trans_lt hi'),sub_zero]

theorem repair_reflection (hv : V.Monic) (hr : V.reverse = V) (hl : V.natDegree ≤ l)
    (h : Q.natDegree ≤ l) (ha : V ∣ Q - reflect l Q)
    (he : (Q - reflect l Q).map modTwo = 0) :
    ∃ A : ℤ[X], A.natDegree ≤ l ∧ A.map modTwo = Q.map modTwo ∧
      V ∣ Q - A ∧ reflect l A = A := by
  obtain ⟨U,hU⟩ := ha
  have hu : U.natDegree ≤ l - V.natDegree := by
    by_cases hz : U = 0
    · simp [hz]
    have hb : (V*U).natDegree ≤ l := by
      rw [← hU]
      exact natDegree_sub_le _ _ |>.trans (max_le h (reflect_le h))
    rw [natDegree_mul hv.ne_zero hz] at hb
    omega
  have hrf (B : ℤ[X]) (hb : B.natDegree ≤ l - V.natDegree) :
      reflect l (V*B) = V * reflect (l-V.natDegree) B := by
    have e := reflect_mul V B (le_refl V.natDegree) hb
    rwa [Nat.add_sub_of_le hl,← reverse,hr] at e
  have hanti : reflect (l-V.natDegree) U = -U := by
    apply mul_left_cancel₀ hv.ne_zero
    rw [← hrf U hu,mul_neg,← hU,reflect_sub,neg_sub]
    congr 1
    ext i
    rw [coeff_reflect,coeff_reflect,revAt_invol]
  rw [hU,Polynomial.map_mul] at he
  have hu0 := (mul_eq_zero.mp he).resolve_left (hv.map modTwo).ne_zero
  obtain ⟨B,hb,hb0,hBU⟩ := skew_split hu hanti hu0
  refine ⟨Q - V*B, (natDegree_sub_le _ _).trans (max_le h
    (natDegree_mul_le.trans (by omega))),?_,?_,?_⟩
  · rw [Polynomial.map_sub,Polynomial.map_mul,hb0,mul_zero,sub_zero]
  · rw [sub_sub_cancel]
    exact dvd_mul_right _ _
  · rw [reflect_sub,hrf B hb]
    rw [hBU,mul_sub] at hU
    linear_combination -hU

end
end Arithmetic
