import Transport.Affine
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The displacement is computed in the integers, including for decreasing slots. -/
namespace Transport

open Finset

variable {d : ℕ}

def displacement (σ : Rearr d) : ℤ :=
  ∑ i, (indices (σ i) - indices i) ^ 2

/-- Equation (12). -/
theorem eq12 (σ : Rearr d) :
    displacement σ = 2 * (∑ i : Fin d, indices i ^ 2) -
      2 * ∑ i, indices i * indices (σ i) := by
  have sq : (∑ i, indices (σ i) ^ 2) = ∑ i : Fin d, indices i ^ 2 :=
    Equiv.sum_comp σ (fun i => indices i ^ 2)
  have terms (i : Fin d) : (indices (σ i) - indices i) ^ 2 =
      indices (σ i) ^ 2 + indices i ^ 2 - 2 * (indices i * indices (σ i)) := by ring
  simp only [displacement, terms, sum_sub_distrib, sum_add_distrib, sq, ← mul_sum]
  ring

theorem displacement_reading :
    IsReading (indices (d := d)) displacement := by
  refine ⟨2 * ∑ i : Fin d, indices i ^ 2, fun i => -2 * indices i, fun σ => ?_⟩
  simp only [eq12, mul_assoc, ← mul_sum, neg_mul, sum_neg_distrib, sub_eq_add_neg]

theorem displacement_zero (σ : Rearr d) : displacement σ = 0 ↔ σ = 1 := by
  constructor
  · intro h
    apply Equiv.Perm.ext
    intro i
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun j => (indices (σ j) - indices j) ^ 2)
      (fun _ _ => sq_nonneg _)).mp h i (mem_univ i)
    apply Fin.ext
    change (σ i).val = i.val
    exact Int.ofNat_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
  · rintro rfl
    simp [displacement]

theorem displacement_bounds (σ : Rearr d) :
    0 ≤ displacement σ ∧ displacement σ ≤ (d : ℤ)^3 := by
  constructor
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · calc
      _ ≤ ∑ _ : Fin d, (d : ℤ) ^ 2 := by
        apply sum_le_sum
        intro i _
        apply sq_le_sq' <;> unfold indices <;> omega
      _ = (d : ℤ) ^ 3 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem displacement_pos {σ : Rearr d} (h : σ ≠ 1) : 1 ≤ displacement σ := by
  have hp := (displacement_bounds σ).1
  have hn := mt (displacement_zero σ).mp h
  omega

/-- The nonconstant zero-gap entries in §6 are covered by this form.
Other entries are constants or integer multiples of the displacement. -/
theorem shifted_reading (i : Fin d) :
    IsReading indices (fun σ => (d : ℤ) * displacement σ + indices (σ i) - indices i) :=
  sub_reading (add_reading (scale_reading _ displacement_reading) (slot_reading indices i))
    (constant_reading indices _)

/-- Reading reconstructed digits at fixed positions preserves affinity. -/
theorem radix_reading {I : Type*} [Fintype I] (j t : ℤ) (w : I → ℤ)
    (digits : I → Rearr d → ℤ) (hd : ∀ i, IsReading indices (digits i)) :
    IsReading indices (fun σ => j + t * (∑ i, w i * digits i σ)) :=
  add_reading (constant_reading indices j) (scale_reading t
    (sum_reading univ (fun i σ => w i * digits i σ) fun i _ => scale_reading _ (hd i)))

end Transport
