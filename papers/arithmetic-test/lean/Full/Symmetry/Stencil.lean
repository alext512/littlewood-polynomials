import Symmetry.Vandermonde

namespace Symmetry
open Finset

open Polynomial
noncomputable section

def stencil (m e d : ℕ) : ℤ[X] := (vand m d)^e * (delta d)^4

variable {m e d b k : ℕ}

theorem stencil_order (h : k ≤ height m*e + 4) :
    (delta d)^k ∣ stencil m e d := by
  apply (pow_dvd_pow (delta d) h).trans
  rw [stencil,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (vand_order _ _) _) dvd_rfl

theorem stencil_period (h : height m*e + 4 ≤ k)
    (a : d ∣ b) (p : ∀ i, 0 < i → i < m → d*i ∣ b) :
    stencil m e d ∣ (delta b)^k := by
  refine dvd_trans ?_ (pow_dvd_pow (delta b) h)
  rw [stencil,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (vand_period p) _)
    (pow_dvd_pow_of_dvd (delta_dvd a) _)

theorem stencil_budget {a : ℕ} (h : m.factorial ≤ 2^a) (d e : ℕ) :
    Budget (stencil m e d) (2^(a*e+4)) := by
  have b := (vand_budget m d).mono (d := (2:ℝ)^a) (by exact_mod_cast h)
  rw [stencil,pow_add,pow_mul]
  exact (b.pow e).mul ((Budget.diff d).pow _)

theorem stencil_degree (m e d : ℕ) :
    (stencil m e d).natDegree ≤ (height m * e * m + 4)*d := by
  unfold stencil
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow]
  refine (Nat.add_le_add (Nat.mul_le_mul_left e (vand_degree m d)) (dp_le d 4)).trans ?_
  exact le_of_eq (by ring)

theorem stencil_unit (m e : ℕ) :
    |((stencil m e 1).coeff 0 : ℝ)| = 1 := by
  have t : (stencil m e 1).coeff 0 = ((-1:ℤ)^height m)^e * (-1:ℤ)^4 := by
    change constantCoeff (stencil m e 1) = _
    rw [stencil,map_mul,map_pow,map_pow]
    have a : constantCoeff (vand m 1) = (-1:ℤ)^height m := vand_constant m (by decide)
    rw [a]
    simp [delta]
  rw [t]
  simp [abs_mul,abs_pow]

theorem factorial_bound (m : ℕ) : m.factorial ≤ m^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))

theorem factorial_two (r : ℕ) : (2^r).factorial ≤ 2^(r*(2^r)) := by
  rw [pow_mul]
  exact factorial_bound _

end

end Symmetry
