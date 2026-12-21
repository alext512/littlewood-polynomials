import Arithmetic.Binomial
import Mathlib.Data.Nat.Choose.Bounds

/-! The estimates of §25, including the truncated reciprocal and the
explicit remainder height. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def truncatedInverse (P : ℂ[X]) (n : ℕ) :=
  reflect n (X^(P.natDegree+n) /ₘ P)

def remainderHeight (n d : ℕ) := 1 + 2^d * (n+1) * (n+d).choose d

variable {P A : ℂ[X]} {n i : ℕ} {H : ℝ}

theorem truncatedInverse_correct (hp : P.Monic) (hi : i ≤ n) :
    (P.reverse * truncatedInverse P n).coeff i = (1:ℂ[X]).coeff i := by
  have hd : (X^(P.natDegree+n) /ₘ P).natDegree ≤ n := by
    rw [natDegree_divByMonic _ hp,natDegree_X_pow]
    omega
  have he := congrArg (fun Q => (reflect (P.natDegree+n) Q).coeff i)
    (modByMonic_add_div (X^(P.natDegree+n)) hp)
  simp only [reflect_add,reflect_mul _ _ le_rfl hd,coeff_add,reflect_monomial,revAt_le (le_refl _),
    Nat.sub_self,pow_zero] at he
  have h0 : (reflect (P.natDegree+n) (X^(P.natDegree+n) %ₘ P)).coeff i = 0 := by
    rw [coeff_reflect,revAt_le (by omega)]
    apply coeff_eq_zero_of_degree_lt
    apply (degree_modByMonic_lt _ hp).trans_le
    rw [degree_eq_natDegree hp.ne_zero]
    exact_mod_cast (show P.natDegree ≤ P.natDegree+n-i by omega)
  rw [h0,zero_add] at he
  exact he

theorem truncatedInverse_bound (hp : P.Monic) (hu : UnitRoots P)
    (hi : i ≤ n) :
    ‖(truncatedInverse P n).coeff i‖ ≤ ((n+P.natDegree).choose P.natDegree : ℝ) := by
  have hh : CoeffBound (X^(P.natDegree+n)) 1 := by
    intro j
    rw [coeff_X_pow]
    split <;> simp
  rw [truncatedInverse,coeff_reflect,revAt_le hi]
  have he := quotient_choose hp hu (natDegree_X_pow_le _) hh (n-i) (by omega)
  rw [one_mul] at he
  exact he.trans (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))

theorem quotient_height (hp : P.Monic) (hu : UnitRoots P)
    (hd : A.natDegree ≤ n) (ha : CoeffBound A H) :
    CoeffBound (A /ₘ P) (H * (n.choose P.natDegree:ℝ)) := by
  intro i
  by_cases hi : i ≤ n
  · exact (quotient_choose hp hu hd ha i hi).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) ha.nonneg)
  have he := (natDegree_le_natDegree (degree_divByMonic_le A P)).trans hd
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt (lt_of_not_ge hi)),norm_zero]
  exact mul_nonneg ha.nonneg (Nat.cast_nonneg _)

theorem unit_height (hp : P.Monic) (hu : UnitRoots P) :
    CoeffBound P (2^P.natDegree) := by
  intro i
  by_cases hi : i ≤ P.natDegree
  · exact (single_le_sum (f := fun j => ‖P.coeff j‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (Nat.lt_succ.mpr hi))).trans (unit_coeff_sum hp hu)
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),norm_zero]
  positivity

theorem remainder_height (hp : P.Monic) (hu : UnitRoots P)
    (hd : A.natDegree ≤ n) (ha : CoeffBound A 1) :
    CoeffBound (A %ₘ P) (remainderHeight n P.natDegree) := by
  intro i
  by_cases hi : i ≤ n
  · have hq := quotient_height hp hu hd ha
    rw [one_mul] at hq
    have hc : ‖(P*(A /ₘ P)).coeff i‖ ≤
        (i+1:ℝ) * (2^P.natDegree * (n.choose P.natDegree:ℝ)) := by
      rw [coeff_mul]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2^P.natDegree * (n.choose P.natDegree:ℝ)) ?_).trans_eq ?_)
      · intro ij _
        rw [norm_mul]
        exact mul_le_mul (unit_height hp hu ij.1) (hq ij.2) (norm_nonneg _) (by positivity)
      · rw [Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rw [modByMonic_eq_sub_mul_div _ hp,coeff_sub,remainderHeight]
    push_cast
    refine (norm_sub_le _ _).trans (add_le_add (ha i) (hc.trans ?_))
    rw [← mul_assoc,mul_comm (i+1:ℝ)]
    have he := Nat.choose_le_add n P.natDegree P.natDegree
    gcongr
  have he := (natDegree_le_natDegree (degree_modByMonic_le_left (p := A) (q := P))).trans hd
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt (lt_of_not_ge hi)),norm_zero]
  positivity

end
end Arithmetic
