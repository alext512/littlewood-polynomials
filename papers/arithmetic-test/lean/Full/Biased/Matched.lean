import Biased.Arc
import Biased.Shift
import Biased.Small

namespace Biased
open Finset

/-! The real part is positive at every tested frequency. -/

noncomputable section
open Real
variable {m k L : ℕ}

theorem accumulated {w u : Bias m} (h : bounded w) (b : cubic w u ≤ 1/512) :
    ∑ j, |(centered (w j) (π*u j)).im| ≤ 1/8 := by
  unfold cubic at b
  calc
    _ ≤ ∑ j, 64 * (variance (w j) * |w j| * |u j|^3) :=
        sum_le_sum (fun j _ => arc_imag (h j) _)
    _ ≤ _ := by rw [← mul_sum]; linarith

theorem good {A : Table m k} {a : Mode k L} {w : Bias m} {g : Rounding m k L}
    (h : bounded w) (b : Tested w (residual A g a) (g a)) :
    0 < (transform A w a).re := by
  rw [extract_phase b]
  exact real_positive _ (fun j => arc_real (h j) (b.square j)) (accumulated h b.cube)

end

end Biased
