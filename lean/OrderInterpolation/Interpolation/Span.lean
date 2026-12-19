import Interpolation.Phase
import Mathlib.Data.Complex.BigOperators

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! Linearity acts on an arbitrary finite collection of selected columns.
A spanning identity must hold on the entire nonnegative axis. -/

variable {ι : Type*} [Fintype ι] {H : ℤ[X]} {n : ℕ} {w u : ℕ → ℝ}

def Represented (F : ι → ℕ → ℂ) (u : ℕ → ℝ) : Prop :=
  ∃ a : ι → ℂ, ∀ j, (u j : ℂ) = ∑ i, a i * F i j

theorem expand_left {F : ι → ℕ → ℂ} {a : ι → ℂ}
    (span : ∀ j, (u j : ℂ) = ∑ i, a i * F i j) (n) (w : ℕ → ℝ) :
    ((∑ j ∈ range n, w j * u j : ℝ) : ℂ) =
      ∑ i, a i * ∑ j ∈ range n, (w j:ℂ) * F i j := by
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,span,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expand_right {F : ι → ℕ → ℂ} {a : ι → ℂ}
    (span : ∀ j, (u j : ℂ) = ∑ i, a i * F i j) (H : ℤ[X]) :
    (pair u H : ℂ) = ∑ i, a i * pair (F i) H := by
  simp only [support_pair,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,span,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem from_span {F : ι → ℕ → ℂ} (span : Represented F u)
    (test : ∀ i, Matches n (fun j => (w j : ℂ)) H (F i)) : Matches n w H u := by
  obtain ⟨a,ha⟩ := span
  unfold Matches
  apply Complex.ofReal_injective
  rw [expand_left ha,expand_right ha]
  exact sum_congr rfl (fun i _ => congrArg (a i * ·) (test i))

end

end Interpolation
