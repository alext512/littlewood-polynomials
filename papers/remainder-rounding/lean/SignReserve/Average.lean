import SignReserve.Copies
import SignReserve.Choices
import Mathlib.Tactic.FieldSimp

namespace SignReserve
open Finset Polynomial
noncomputable section

def rate (d n : ℕ) : ℝ := 8*(d:ℝ)^2/n

theorem single_mean {L G : ℤ[X]} {d n j : ℕ} {B : Finset ℕ}
    (h : Signed L d) (g : GcdOf L d G) (hj : j < n) (size : 16*d^2*(B.card+1) ≤ n) :
    ∃ a : ℕ → ℝ, (∀ x, |a x| ≤ rate d n) ∧
      ∑ x ∈ range n \ B, a x • realCol (column G) x = realCol (column G) j := by
  classical
  let U := choices L d n j B
  let P := sites L d n j
  let R := realCol (column G)
  have ex (t : ℕ) (ht : t ∈ U) :
      ∃ f : ℕ → ℝ, (∀ x, |f x| ≤ if x ∈ P t then 1 else 0) ∧
        ∑ x ∈ range n \ B, f x • R x = R j := by
    obtain ⟨le,away⟩ := chosen ht
    obtain ⟨c,bit,eq⟩ := copy_signs h g le j
    have sub : P t ⊆ range n \ B := fun i hi =>
      mem_sdiff.mpr ⟨sites_in L le hj hi, fun b => disjoint_left.mp away hi b⟩
    refine ⟨fun x => if x ∈ P t then (c x : ℝ) else 0,fun x => ?_,?_⟩
    · by_cases hx : x ∈ P t
      · simp only [if_pos hx]
        exact_mod_cast (bit x hx).abs.le
      · simp [hx]
    · have eq' := congrArg toR eq
      simp only [toR_sum,toR_smul] at eq'
      refine (sum_subset sub ?_).symm.trans ?_
      · intro x _ no
        simp [no]
      · refine (sum_congr rfl ?_).trans eq'
        intro x hx
        simp only [if_pos hx]
        rfl
  choose! f hf e using ex
  have pos : 0 < (U.card:ℝ) := by
    exact_mod_cast card_pos.mpr (choice_exists h.pos size L j)
  have posn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨fun x => (U.card:ℝ)⁻¹ * ∑ t ∈ U, f t x,fun x => ?_,?_⟩
  · have total : |∑ t ∈ U, f t x| ≤ (d:ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply (sum_le_sum (fun t ht => hf t ht x)).trans
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast choice_hits L d n j x B
    have cap : (n:ℝ) ≤ 8*(d:ℝ)*(U.card:ℝ) := by exact_mod_cast choice_count h.pos size L j
    rw [abs_mul,abs_inv,abs_of_pos pos,rate,inv_mul_le_iff₀ pos,← mul_div_assoc,le_div_iff₀ posn]
    exact (mul_le_mul_of_nonneg_right total posn.le).trans
      ((mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg d)).trans (by exact le_of_eq (by ring)))
  · change ∑ x ∈ range n \ B, ((U.card:ℝ)⁻¹ * ∑ t ∈ U, f t x) • R x = R j
    simp only [mul_smul, ← Finset.smul_sum, Finset.sum_smul]
    rw [sum_comm]
    have eq : ∑ t ∈ U, ∑ x ∈ range n \ B, f t x • R x = (U.card:ℝ) • R j := by
      rw [sum_congr rfl e,sum_const,Nat.cast_smul_eq_nsmul]
    rw [eq,inv_smul_smul₀ pos.ne']

end
end SignReserve
