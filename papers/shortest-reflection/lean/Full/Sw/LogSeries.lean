import Sw.PaperLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

def term (x : ℝ) (i : ℕ) := 2 * (1 / (2*(i:ℝ)+1)) * x^(2*i+1)
def partialLog (x : ℝ) := ∑ i ∈ range 16, term x i
def tailLog (x : ℝ) := 2*x^33 / (33*(1-x^2))

theorem series (a : 1 ≤ y) (e : z = (y-1)/(y+1)) :
    HasSum (term z) (log y) := by
  have t := Real.hasSum_log_one_add (sub_nonneg.mpr a)
  rwa [show y-1+2=y+1 by ring,←e,show 1+(y-1)=y by ring] at t

theorem upper_term (p : 0 ≤ z) (i : ℕ) :
    term z (i+16) ≤ (2*z^33/33)*(z^2)^i := by
  rw [term,show 2*(i+16)+1=33+2*i by omega,pow_add,pow_mul]
  push_cast
  refine le_trans (b:=2*(1/33)*(z^33*(z^2)^i)) ?_ (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg i (α:=ℝ)]))
    (by norm_num)) (by positivity)

theorem paper_13 (a : 1 ≤ y) (e : z = (y-1)/(y+1)) :
    partialLog z ≤ log y ∧ log y ≤ partialLog z + tailLog z := by
  have p : 0 ≤ z := by rw [e]; exact div_nonneg (by linarith) (by linarith)
  have l : z < 1 := by rw [e,div_lt_one (by linarith)]; linarith
  have m := (hasSum_nat_add_iff' 16).mpr (series a e)
  have g := (hasSum_geometric_of_lt_one (sq_nonneg z)
    (pow_lt_one₀ p l (by decide : (2:ℕ) ≠ 0))).mul_left (2*z^33/33)
  have b : log y - partialLog z ≤ tailLog z := by
    change log y - ∑ i ∈ range 16, term z i ≤ _
    rw [←m.tsum_eq]
    refine le_trans (m.summable.tsum_le_tsum (upper_term p) g.summable) ?_
    rw [g.tsum_eq,tailLog,div_mul_eq_div_div,div_eq_mul_inv _ (1-z^2)]
  have w : 0 ≤ log y - partialLog z := by
    unfold partialLog
    rw [←m.tsum_eq]
    exact tsum_nonneg fun i => by unfold term; positivity
  constructor <;> linarith

end LogTest

end
end Shortest.Frequency
