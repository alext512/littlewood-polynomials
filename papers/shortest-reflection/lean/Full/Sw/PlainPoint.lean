import Sw.PlainPhase

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
set_option exponentiation.threshold 62000
variable {d n i k r q G L p j : ℕ} {μ : ℕ → ℕ} {u c : Seq ℝ} {g : Seq ℤ}

theorem paper_stencil : ∃ A, Stencil 168781724 (2^61) A :=
  stencil rfl (by decide)

theorem paper_19 (hi : k ≤ 168781724) (hn : 2^61181 ≤ n)
    (f : Plain k (u - liftZ g)) (near : ∀ i < n, |u i| ≤ 1/2)
    (budget : energy n u ≤ 2^82) :
    (∀ i < n, u i^2 ≤ 4*((2:ℝ)^62)^3*2^82/n) ∧
    4*((2:ℝ)^62)^3*2^82/n < Real.exp (-42000) := by
  obtain ⟨A,h⟩ := paper_stencil
  have b : Cut k 1 (2^61) A :=
    ⟨h.top,h.unit,h.width,h.budget,(pow_dvd_pow _ hi).trans h.order,
      (dvd_pow_self _ (by decide : 168781724 ≠ 0)).trans h.order,fun i => by have := h.height i; omega⟩
  have fit : 4*2^61 ≤ n :=
    le_trans (by decide : 4*2^61 ≤ 2^64)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 64 ≤ 61181)).trans hn)
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 4*2^61) fit)
  constructor
  · intro j hj
    rw [le_div_iff₀ nn,mul_comm]
    exact (dispersion b (show Repeats 1 0 by intro j; rfl) (u:=u) (g:=g)
      (by simpa only [sub_zero] using f) near hj fit).trans
      ((mul_le_mul_of_nonneg_left budget (by positivity)).trans (by norm_num))
  · have l : 4*((2:ℝ)^62)^3*2^82/n ≤ (((2:ℝ)^30400)⁻¹)^2 := by
      rw [div_le_iff₀ nn,mul_comm _ (n:ℝ)]
      exact le_trans (by norm_num) (power_slack hn)
    refine l.trans_lt ?_
    rw [show (-42000:ℝ) = -21000 + -21000 by norm_num,Real.exp_add,←sq]
    exact pow_lt_pow_left₀ sup_margin (by positivity) (by decide)

end
end Shortest.Frequency
