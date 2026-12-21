import Sw.LogLengths
import Sw.Spot

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

/-- k is the number of power columns, including the constant one. -/
def modulus (n : ℕ) := n^1028812880433

def cost (n k : ℕ) : ℝ := 1 + ((k + 923521:ℕ):ℝ)*lg (modulus n)

def limit (n : ℕ) := (2:ℝ)^363 * log n / n

theorem dyadic (n : ℕ) : (69/100:ℝ)*lg n ≤ log n ∧ log n ≤ lg n := by
  have e : log 2 * lg n = log n := mul_div_cancel₀ _ log2pos.ne'
  have r := LogTest.precise_two
  have v := lg_pos n
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [r.1] : 69/100 ≤ log 2) v).trans e.le,
    e.ge.trans (mul_le_of_le_one_left v (by linarith only [r.2]))⟩

theorem charge (k' : k ≤ 1028812880431) (pn : 2 ≤ n) :
    1 ≤ cost n k ∧ cost n k < 2^82*log n ∧ 8200*cost n k < 2^94*log n := by
  have x := lg_two.ge.trans (lg_le pn)
  have f : ((k+923521:ℕ):ℝ) ≤ 1028813803952 := by exact_mod_cast
    (show k+923521 ≤ 1028813803952 by omega)
  have h := mul_le_mul_of_nonneg_right f (lg_pos n)
  have l := (dyadic n).1
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (lg_pos _))
  rw [cost,modulus,lg_pow,Nat.cast_ofNat]
  constructor <;> linarith only [x,h,l]

theorem paid (k' : k ≤ 1028812880431) (pn : 2 ≤ n) :
    8200*cost n k ≤ account n := by
  have h := (charge k' pn).2.2
  unfold account
  linarith only [h,(dyadic n).2,lg_pos n]

theorem proper (n : ℕ) : 0 ≤ limit n :=
  div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)

end Wide

end
end Shortest.Frequency
