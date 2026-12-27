import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}

/-- The factor on either side of the node indexed by j. -/
def ratio (j k : ℕ) := (k:ℝ) / |(k:ℝ)-j|
def slope (j k : ℕ) := (k:ℝ) / ((k:ℝ)+j)

theorem left (j : ℕ) : ∏ k ∈ Icc 1 (j-1), ratio j k = 1 := by
  have eq : ∏ k ∈ Icc 1 (j-1), |(k:ℝ)-j| = ∏ k ∈ Icc 1 (j-1), (k:ℝ) := by
    refine prod_bij (fun i _ => j-i) ?_ ?_ ?_ ?_
    · intro i hi
      have xi := mem_Icc.mp hi
      simp only [Finset.mem_Icc] at *
      omega
    · intro i hi k hk h
      have xi := mem_Icc.mp hi
      have xk := mem_Icc.mp hk
      change j-i=j-k at h
      simp only [Finset.mem_Icc] at *
      omega
    · intro i hi
      have xi := mem_Icc.mp hi
      refine ⟨j-i,?_,?_⟩ <;> simp only [Finset.mem_Icc] at * <;> omega
    · intro i hi
      have xi := mem_Icc.mp hi
      have hi' := mem_Icc.mp hi
      have t : i ≤ j := by omega
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast t)),Nat.cast_sub t]
  have pos : 0 < ∏ k ∈ Icc 1 (j-1), (k:ℝ) := prod_pos fun i hi => by
    exact_mod_cast (show 0 < i from (mem_Icc.mp hi).1)
  unfold ratio
  rw [prod_div_distrib,eq,div_self pos.ne']

theorem right (j m : ℕ) :
    ∏ k ∈ Icc (j+1) m, ratio j k =
    ∏ k ∈ Icc 1 (m-j), (slope j k)⁻¹ := by
  symm
  refine prod_bij (fun i _ => i+j) ?_ ?_ ?_ ?_
  · intro i hi
    have xi := mem_Icc.mp hi
    simp only [Finset.mem_Icc] at *
    omega
  · intro i _ k _ h
    exact Nat.add_right_cancel h
  · intro i hi
    have xi := mem_Icc.mp hi
    refine ⟨i-j,?_,?_⟩ <;> simp only [Finset.mem_Icc] at * <;> omega
  · intro i _
    rw [slope,ratio,inv_div,Nat.cast_add,add_sub_cancel_right,abs_of_nonneg (by positivity)]

end Sampling

end
end LocalXII
