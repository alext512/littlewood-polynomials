import Arithmetic.ColumnSize
import Arithmetic.Projection
import Mathlib.Data.Nat.Choose.Sum

/-! Sharp height control for division by a monic polynomial with all
roots on the unit circle. The linear-factor recurrence is Pascal's rule. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {P A Q : ℂ[X]} {z : ℂ} {n i d : ℕ} {H : ℝ}

theorem divide_linear_last (hp : P.Monic) (z : ℂ) (A : ℂ[X]) :
    A /ₘ ((X-C z)*P) = (A /ₘ P) /ₘ (X-C z) := by
  let r := A %ₘ P + P * C ((A /ₘ P).eval z)
  have he : r + ((X-C z)*P)*((A /ₘ P) /ₘ (X-C z)) = A := by
    have hu := modByMonic_add_div (A /ₘ P) (monic_X_sub_C z)
    rw [modByMonic_X_sub_C_eq_C_eval] at hu
    unfold r
    rw [mul_comm (X-C z) P,mul_assoc P,add_assoc,← mul_add,hu,modByMonic_add_div _ hp]
  have hr : r.natDegree ≤ P.natDegree := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_le_natDegree (degree_modByMonic_le _ hp)
    · exact natDegree_mul_C_le _ _
  have hd : P.natDegree < ((X-C z)*P).natDegree := by
    rw [natDegree_mul (monic_X_sub_C z).ne_zero hp.ne_zero,natDegree_X_sub_C]
    omega
  exact (div_modByMonic_unique _ r ((monic_X_sub_C z).mul hp)
    ⟨he,degree_lt_degree (hr.trans_lt hd)⟩).1

theorem linear_choose (hz : ‖z‖ = 1) (hq : Q.natDegree ≤ n)
    (hh : ∀ i ≤ n, ‖Q.coeff i‖ ≤ H * ((n-i).choose d:ℝ)) :
    ∀ i ≤ n, ‖(Q /ₘ (X-C z)).coeff i‖ ≤ H * ((n-i).choose (d+1):ℝ) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [coeff_divByMonic_X_sub_C,Icc_eq_empty (by omega),sum_empty,norm_zero,Nat.sub_self,
      Nat.choose_zero_succ,Nat.cast_zero,mul_zero]
  | of_succ i hi ih =>
    rw [coeff_divByMonic_X_sub_C_rec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hz,one_mul]
    refine (add_le_add (hh (i+1) hi) ih).trans_eq ?_
    rw [← mul_add,← Nat.cast_add,← Nat.choose_succ_succ,show (n-(i+1)).succ = n-i by omega]

theorem quotient_choose (hp : P.Monic) (hu : UnitRoots P)
    (hd : A.natDegree ≤ n) (ha : CoeffBound A H) :
    ∀ i ≤ n, ‖(A /ₘ P).coeff i‖ ≤ H * ((n-i).choose P.natDegree:ℝ) := by
  induction P using WellFounded.induction (measure (fun Q : ℂ[X] => Q.natDegree)).wf with
  | h P ih =>
    by_cases h1 : P = 1
    · intro i _
      rw [h1,divByMonic_one,natDegree_one,Nat.choose_zero_right,Nat.cast_one,mul_one]
      exact ha i
    have hp' := hp.natDegree_pos.mpr h1
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (ne_of_gt (by
      rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hp'))
    have hz' := hu z hz
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr hz
    have hq := (monic_X_sub_C z).of_mul_monic_left hp
    have he : ((X-C z)*Q).natDegree = Q.natDegree+1 := by
      rw [natDegree_mul (monic_X_sub_C z).ne_zero hq.ne_zero,natDegree_X_sub_C,add_comm]
    have hrec := ih Q (show Q.natDegree < ((X-C z)*Q).natDegree by omega) hq
      (hu.of_dvd (dvd_mul_left _ _))
    rw [divide_linear_last hq,he]
    exact linear_choose hz' ((natDegree_le_natDegree (degree_divByMonic_le _ _)).trans hd) hrec

theorem unit_coeff_choose (hp : P.Monic) (hu : UnitRoots P) :
    ∀ i, ‖P.coeff i‖ ≤ (P.natDegree.choose i:ℝ) := by
  induction P using WellFounded.induction (measure (fun Q : ℂ[X] => Q.natDegree)).wf with
  | h P ih =>
    by_cases h1 : P = 1
    · intro i
      cases i <;> simp [h1,coeff_one]
    have hp' := hp.natDegree_pos.mpr h1
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (ne_of_gt (by
      rw [degree_eq_natDegree hp.ne_zero]; exact_mod_cast hp'))
    have hz' := hu z hz
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr hz
    have hq := (monic_X_sub_C z).of_mul_monic_left hp
    have he : ((X-C z)*Q).natDegree = Q.natDegree+1 := by
      rw [natDegree_mul (monic_X_sub_C z).ne_zero hq.ne_zero,natDegree_X_sub_C,add_comm]
    have hrec := ih Q (show Q.natDegree < ((X-C z)*Q).natDegree by omega) hq
      (hu.of_dvd (dvd_mul_left _ _))
    intro i
    rw [he,sub_mul,coeff_sub,coeff_C_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,hz',one_mul]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,norm_zero,zero_add,Nat.choose_zero_right]
      simpa only [Nat.choose_zero_right] using hrec 0
    | succ i =>
      rw [coeff_X_mul,Nat.choose_succ_succ,Nat.cast_add]
      exact add_le_add (hrec i) (hrec (i+1))

theorem unit_coeff_sum (hp : P.Monic) (hu : UnitRoots P) :
    ∑ i ∈ range (P.natDegree+1), ‖P.coeff i‖ ≤ 2^P.natDegree := by
  refine (sum_le_sum (s := range (P.natDegree+1)) fun i _ => unit_coeff_choose hp hu i).trans_eq ?_
  rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

end
end Arithmetic
