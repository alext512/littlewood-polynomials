import Arithmetic.Collision
import Symmetry.Budget

/-! Removing initial zeros, retaining a unit at each end. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {A Q S : ℤ[X]} {D : ℕ}

theorem unit_abs {x : ℤ} (hc : |x| ≤ 1) (hn : x ≠ 0) : |(x:ℝ)| = 1 := by
  have he := hc.antisymm (show 1 ≤ |x| from abs_pos.mpr hn)
  exact_mod_cast he

theorem unit_monic (h : Q ≠ 0) (hc : ∀ i, |Q.coeff i| ≤ 1) :
    Q.Monic ∨ (-Q).Monic := by
  have hl : |Q.leadingCoeff| ≤ 1 := hc _
  have hn := leadingCoeff_ne_zero.mpr h
  replace hl := abs_le.mp hl
  rw [Monic,Monic,leadingCoeff_neg]
  omega

theorem trim (hx : IsCoprime S X) (h : Q ≠ 0) (hd : Q.natDegree ≤ D)
    (hs : S ∣ Q) (hc : ∀ i, |Q.coeff i| ≤ 1) :
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree ≤ D ∧ S ∣ A ∧
      |(A.coeff 0:ℝ)| = 1 ∧ ∀ i, |A.coeff i| ≤ 1 := by
  have hv : X^Q.natTrailingDegree ∣ Q :=
    X_pow_dvd_iff.mpr fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨A,hA⟩ := hv
  have ha : S ∣ A := hx.pow_right.dvd_of_dvd_mul_left (by rw [← hA]; exact hs : S ∣ X^Q.natTrailingDegree * A)
  have he (i : ℕ) : Q.coeff (i+Q.natTrailingDegree) = A.coeff i := by
    conv_lhs => lhs; rw [hA]
    rw [coeff_X_pow_mul]
  have h0 : A.coeff 0 ≠ 0 := by
    rw [← he,zero_add]
    exact trailingCoeff_nonzero_iff_nonzero.mpr h
  have hn : A ≠ 0 := fun hh => h0 (by rw [hh,coeff_zero])
  have hb (i : ℕ) : |A.coeff i| ≤ 1 := he i ▸ hc (i+Q.natTrailingDegree)
  have ha0 := unit_abs (hb 0) h0
  have haD := (natDegree_le_of_dvd (show A ∣ Q from ⟨_,hA.trans (mul_comm _ _)⟩) h).trans hd
  rcases unit_monic hn hb with hm|hm
  · exact ⟨A,hm,haD,ha,ha0,hb⟩
  · refine ⟨-A,hm,by rwa [natDegree_neg],dvd_neg.mpr ha,?_,?_⟩
    · rwa [coeff_neg,Int.cast_neg,abs_neg]
    · intro i
      rw [coeff_neg,abs_neg]
      exact hb i

theorem tiny_budget (hd : A.natDegree ≤ D) (hc : ∀ i, |A.coeff i| ≤ 1) :
    Symmetry.Budget A (D+1) := by
  refine ⟨by positivity,?_⟩
  intro M u hM hu i
  rw [Symmetry.act_range _ _ _ (Nat.lt_succ_of_le hd)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ j ∈ range (D+1), |(A.coeff j:ℝ) * u (i+j)| ≤ M := by
    intro j _
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hc j)).trans (hu _)
  simpa only [card_range,nsmul_eq_mul,Nat.cast_succ] using sum_le_card_nsmul _ _ _ h

end
end Arithmetic
