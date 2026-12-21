import Transport.Affine
import Mathlib.Data.Fintype.BigOperators

/-! Isolate the identity term before charging the changes of sign. -/
namespace Transport

open Finset

abbrev Moving (d : ℕ) := { σ : Rearr d // σ ≠ 1 }

variable {d : ℕ}

theorem omit_identity (f : Rearr d → ℤ) :
    (∑ σ : Moving d, f σ.val) + f 1 = ∑ σ, f σ := by
  have he : ∀ σ : Rearr d, σ ∈ univ.erase 1 ↔ σ ≠ 1 := by simp
  rw [← sum_subtype (univ.erase 1) he f, sum_erase_add _ _ (mem_univ _)]

theorem moved_sum {x : Fin d → ℤ} {z : Rearr d → ℤ} {p : ℤ}
    (hz : IsReading x z) (hp : z 1 = p) {h : ℕ} (hh : h < d.choose 2) :
    (∑ σ : Moving d, parity σ.val * z σ.val ^ h) = -(p ^ h) := by
  have hj := omit_identity (fun σ => parity σ * z σ ^ h)
  rw [parity_id, one_mul, hp, reading_cancel hz hh] at hj
  exact eq_neg_of_add_eq_zero_left hj

/-- Equation (13), with the source sign factored outside the moving sum. -/
theorem eq13 {z : Rearr d → ℤ} {p : ℤ} (s : ℤ)
    (hz : IsReading indices z) (hp : z 1 = p) {h : ℕ} (hh : h < d.choose 2) :
    -2 * s * (∑ σ : Moving d, parity σ.val * z σ.val ^ h) = 2 * s * p ^ h := by
  rw [moved_sum hz hp hh]
  ring

def change (b v : ℤ) (h : ℕ) : ℤ := (-b) * v ^ h - b * v ^ h

/-- The actual change at the hit is the new signed power minus the old one. -/
theorem one_copy {z : Rearr d → ℤ} {p : ℤ} (s : ℤ)
    (hz : IsReading indices z) (hp : z 1 = p) {h : ℕ} (hh : h < d.choose 2) :
    (∑ σ : Moving d, change (s * parity σ.val) (z σ.val) h) = 2 * s * p ^ h := by
  rw [← eq13 s hz hp hh, mul_sum]
  apply sum_congr rfl
  intro σ _
  unfold change
  ring

end Transport
