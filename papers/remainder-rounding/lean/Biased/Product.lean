import Biased.Model

namespace Biased
open Finset

/-! Product weights and the exact sum over independent sign choices. -/

noncomputable section
variable {m k L : ℕ}

theorem tilt_sum (w : ℝ) : ∑ b : Bool, tilt w b = 1 := by
  simp [tilt,sign,Fintype.sum_bool]
  ring

theorem tilt_mean (w : ℝ) : ∑ b : Bool, tilt w b * sign b = w := by
  simp [tilt,sign,Fintype.sum_bool]
  ring

theorem tilt_nonneg {w : ℝ} (h : |w| ≤ 1) (b : Bool) : 0 ≤ tilt w b := by
  obtain ⟨a,c⟩ := abs_le.mp h
  cases b <;> simp [tilt,sign] <;> linarith

theorem weight_nonneg {w : Bias m} (h : bounded w) (s : Sample m) :
    0 ≤ weight w s := prod_nonneg (fun j _ => tilt_nonneg (h j) _)

theorem weight_sum (w : Bias m) : ∑ s : Sample m, weight w s = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ : Fin m => Bool) (fun j b => tilt (w j) b)]
  exact prod_eq_one (fun _ _ => tilt_sum _)

theorem independent (w : Bias m) (f : Fin m → Bool → ℂ) :
    ∑ s : Sample m, (weight w s : ℂ) * ∏ j, f j (s j) =
      ∏ j, ∑ b : Bool, (tilt (w j) b : ℂ) * f j b := by
  rw [Fintype.prod_sum (κ := fun _ : Fin m => Bool)]
  apply sum_congr rfl
  intro s _
  simp [weight,prod_mul_distrib]

theorem exists_signs {A : Table m k} {w : Bias m} (h : 0 < probability A w) :
    ∃ s, ZeroEvent A s ∧ 0 < weight w s := by
  by_contra! h0
  apply not_le.mpr h
  exact sum_nonpos (fun s _ => by split; exact h0 s (by assumption); exact le_rfl)

end

end Biased
