import SignReserve.Entry
import SignReserve.Spanner
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Exponent in an elementary absolute bound on every square minor. -/
def minorBits (r b : ℕ) := (r+b)*r
def volBits (d r n : ℕ) := minorBits r (entryBits d n)

theorem minor_bound {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (A : Matrix ι ι ℝ) (cap : ∀ i j, |A i j| ≤ 2^b) :
    |A.det| ≤ 2^minorBits (Fintype.card ι) b := by
  let r := Fintype.card ι
  have count : (Nat.factorial r:ℝ) ≤ ((2:ℝ)^r)^r := by
    exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (le_of_lt (show r < 2 ^ r from r.lt_two_pow_self)) r)
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ((2:ℝ)^b)^r := by
      apply sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      have h := Finset.prod_le_prod (s:=univ) (fun i _ => abs_nonneg (A (σ i) i))
        (fun i _ => cap (σ i) i)
      rwa [prod_const,card_univ] at h
    _ = (Nat.factorial r:ℝ)*((2:ℝ)^b)^r := by
      rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    _ ≤ ((2:ℝ)^r)^r * ((2:ℝ)^b)^r := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]; rfl

theorem volume_bound {L G : ℤ[X]} {d n : ℕ} (g : GcdOf L d G) (h : Signed L d)
    (A : Fin G.natDegree → Fin n) : volume (column G) A ≤ 2^volBits d G.natDegree n := by
  have e := minor_bound (b:=entryBits d n) (Mat (column G) A)
    (fun i j => real_bound g h (A i).isLt.le j)
  rwa [Fintype.card_fin] at e

end
end SignReserve
