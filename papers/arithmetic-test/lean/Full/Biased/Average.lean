import Biased.Decay
import Biased.Matched

namespace Biased
open Finset

/-! Pay for at most L^k - 1 untested modes. The zero mode is exact. -/

noncomputable section
open Real
variable {m k L : ℕ}

theorem count_modes (k L : ℕ) :
    (Fintype.card (Mode k L) : ℝ) = (L:ℝ)^k := by
  simp [Mode,Fintype.card_fun]

theorem uniform {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 0 < L) (h : Test A w g) (a : Mode k L) :
    -(((L:ℝ)^k)⁻¹^2) ≤ (transform A w a).re := by
  rcases le_or_gt (energy w (residual A g a)) (k * Real.log L) with b|b
  · exact (neg_nonpos.mpr (sq_nonneg _)).trans (good h.means (h.inside a b)).le
  · exact (abs_le.mp ((Complex.abs_re_le_norm _).trans (tail hl h a b))).1

theorem total {A : Table m k} {w : Bias m} {g : Rounding m k L}
    (hl : 0 < L) (h : Test A w g) :
    1 + ((L:ℝ)^k)⁻¹^2 - (L:ℝ)^k * ((L:ℝ)^k)⁻¹^2 ≤
      ∑ a : Mode k L, (transform A w a).re := by
  classical
  let d := ((L:ℝ)^k)⁻¹^2
  have b (a : Mode k L) :
      (if a = origin k hl then 1+d else 0) - d ≤ (transform A w a).re := by
    split
    · rename_i e
      rw [e,origin_term,Complex.one_re,add_sub_cancel_right]
    · rw [zero_sub]; exact uniform hl h a
  have t := sum_le_sum (s := univ) (fun a _ => b a)
  rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),sum_const,card_univ,
    nsmul_eq_mul,count_modes] at t
  exact t

end

end Biased
