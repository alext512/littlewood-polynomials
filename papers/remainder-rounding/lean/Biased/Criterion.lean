import Biased.Lower

namespace Biased
open Finset

/-! Finite Fourier test with the full statement of (2). -/

noncomputable section
variable {m k L : ℕ}

theorem finite_fourier {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 2 ≤ L) (hk : 0 < k) (h : Test A w g) :
    ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ ≤ probability A w ∧
    1/2 * ((L:ℝ)^k)⁻¹ ≤ ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ :=
  ⟨lower (by omega) h,half hl hk⟩

theorem support {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 2 ≤ L) (hk : 0 < k) (h : Test A w g) :
    ∃ s, ZeroEvent A s ∧ 0 < weight w s := by
  obtain ⟨p,q⟩ := finite_fourier hl hk h
  exact exists_signs (lt_of_lt_of_le (by positivity) (q.trans p))

theorem local_choices {A : Table m k} {w : Bias m} (hl : 2 ≤ L) (hk : 0 < k)
    (len : ∀ t, ∑ j, |A j t| < (L:ℤ)) (means : ∀ j, |w j| ≤ 1)
    (choices : ∀ a : Mode k L, ∃ d : Fin m → ℤ,
      let u := fun j => (2 / (L:ℝ)) * (∑ t, (a t).val * (A j t : ℝ)) + d j
      (∀ j, |u j| ≤ 1/2) ∧
      ((∑ j, (1-w j^2) * (u j)^2) ≤ k * Real.log L →
       (∀ j, (1-w j^2) * (u j)^2 ≤ 1/32) ∧
       (∑ j, (1-w j^2) * |w j| * |u j|^3) ≤ 1/512 ∧
       ∃ z : ℤ, (∑ j, w j * u j) - ∑ j, (d j : ℝ) = 2 * z)) :
    ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ ≤
      (∑ s : Sample m, if ZeroEvent A s then ∏ j, ((1 + sign (s j) * w j) / 2) else 0) ∧
    1/2 * ((L:ℝ)^k)⁻¹ ≤ ((L:ℝ)^k)⁻¹ - ((L:ℝ)^(2*k))⁻¹ := by
  obtain ⟨g,b⟩ := Classical.axiomOfChoice choices
  apply finite_fourier hl hk (g := g) (A := A) (w := w)
  refine ⟨len,means,fun a => (b a).1,?_⟩
  intro a t
  obtain ⟨sq,cu,ev⟩ := (b a).2 t
  exact ⟨sq,cu,ev⟩

end

end Biased
