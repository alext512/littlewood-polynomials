import Arithmetic.StrideProduct
import Arithmetic.Reject
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum

/-! On a fixed progression the successive columns are binomial
polynomials, including when a progression is shorter than the degree. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {Q : ℤ[X]} {n d J k : ℕ}

def falling (i : ℕ) : ℝ[X] := C (i.factorial:ℝ)⁻¹ * descPochhammer ℝ i

theorem falling_degree (i : ℕ) : (falling i).natDegree ≤ i := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,descPochhammer_natDegree,zero_add]

theorem falling_at (i t : ℕ) : (falling i).eval (t:ℝ) = t.choose i := by
  rw [falling,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos i).ne') _

def differenceTerm (Q : ℤ[X]) (J r h : ℕ) := (X^r * (X^J-1)^h) %ₘ Q

theorem progression_remainder (hm : Q.Monic) (hq : Q ∣ (X^J-1)^(k+1)) (r t : ℕ) :
    X^(r+J*t) %ₘ Q = ∑ h ∈ range (k+1), (t.choose h:ℕ) • differenceTerm Q J r h := by
  have he : (X:ℤ[X]) ^ (r+J*t) =
      ∑ h ∈ range (t+1), (t.choose h:ℕ) • (X^r * (X^J-1)^h) := by
    rw [pow_add,pow_mul,show (X:ℤ[X])^J = (X^J-1)+1 by ring,add_pow,mul_sum]
    exact sum_congr rfl fun h _ => by rw [one_pow,mul_one,← Polynomial.natCast_mul]; ring
  rw [he,← modByMonicHom_apply,map_sum]
  simp only [map_nsmul,modByMonicHom_apply]
  apply sum_congr_of_eq_on_inter
  · intro h _ hne
    have hh := Nat.le_of_not_gt (mt mem_range.mpr hne)
    rw [(modByMonic_eq_zero_iff_dvd hm).mpr
      (dvd_mul_of_dvd_right (hq.trans (pow_dvd_pow _ hh)) _),smul_zero]
  · intro h _ hne
    have hh : t < h := Nat.le_of_not_gt (mt mem_range.mpr hne)
    rw [Nat.choose_eq_zero_of_lt hh,zero_smul]
  · exact fun _ _ _ => rfl

def sitePoly (Q : ℤ[X]) (J k r i : ℕ) : ℝ[X] :=
  ∑ h ∈ range (k+1), C (((differenceTerm Q J r h).coeff i:ℤ):ℝ) * falling h

theorem sitePoly_degree (Q : ℤ[X]) (J k r i : ℕ) : (sitePoly Q J k r i).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro h hh
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (falling_degree h).trans (Nat.le_of_lt_succ (mem_range.mp hh))

theorem sitePoly_at (hm : Q.Monic) (hq : Q ∣ (X^J-1)^(k+1)) (r i t : ℕ) :
    (sitePoly Q J k r i).eval (t:ℝ) = ((coord Q (r+J*t) i:ℤ):ℝ) := by
  rw [sitePoly,eval_finset_sum,coord,progression_remainder hm hq,finset_sum_coeff,Int.cast_sum]
  apply sum_congr rfl
  intro h _
  simp [eval_mul,falling_at,coeff_smul,nsmul_eq_mul,mul_comm]

namespace Body

def Along (A : Fin n → Vector d) (J k : ℕ) : Prop :=
  ∀ (L : Form d) (r : ℕ), ∃ P : ℝ[X], P.natDegree ≤ k ∧
    ∀ (j : Fin n) (t : ℕ), j.val = r + J*t → L (A j) = P.eval (t:ℝ)

theorem along (hm : Q.Monic) (hq : Q ∣ (X^J-1)^(k+1)) (n : ℕ) :
    Along (col (matrix n Q)) J k := by
  intro L r
  obtain ⟨u,rfl⟩ := dot_surj L
  refine ⟨∑ i, C (u i) * sitePoly Q J k r i,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    exact sitePoly_degree _ _ _ _ _
  · intro j t h
    simp only [dot_apply,col,matrix,h,eval_finset_sum,eval_mul,eval_C,sitePoly_at hm hq]

end Body
end
end Arithmetic
