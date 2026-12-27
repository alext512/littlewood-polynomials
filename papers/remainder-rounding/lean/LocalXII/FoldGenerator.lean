import LocalXII.EquationsD
import LocalXII.RefRead

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Input
variable {n d : ℕ} {mode : Option ℤ} {σ : ℤ} {P Q H K : ℤ[X]} {W : ℝ[X]}

/-- Scaling a column over the integers, including the empty quotient. -/
theorem zscale (hp : P.Monic) (a : ℤ) (Q : ℤ[X]) :
    (C a * Q)%ₘ P = C a * (Q%ₘ P) := by
  by_cases zero : a = 0
  · simp [zero]
  rw [← Compression.rem_scale hp]
  exact (modByMonic_eq_self_iff hp).mpr
    ((degree_C_mul zero).trans_lt (degree_modByMonic_lt Q hp))

theorem column_eq (hp : P.Monic) (h : d < n) (σ : ℤ) :
    foldedColumn P n (some σ) d =
      X^d%ₘ P + C σ * (X^(n-1-d)%ₘ P) := by
  rw [foldedColumn,mix,reflect_monomial,revAt_le (by omega),add_modByMonic,zscale hp]
  simp

/-- Each column is generated over ℤ by the first degree(P) columns.
The same integral multipliers work for both signs and the unfolded case. -/
theorem folded_generation (hp : P.Monic) (recip : P ∣ P.reverse)
    (h : d < n) (mode : Option ℤ) :
    foldedColumn P n mode d =
      ∑ i ∈ range P.natDegree, C ((X^d%ₘ P).coeff i) * foldedColumn P n mode i := by
  let V := X^d %ₘ P
  have sm : (V - X^d).natDegree < n := by
    have low : (X^d:ℤ[X]).natDegree < n := by rwa [natDegree_X_pow]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (natDegree_modByMonic_le_left.trans_lt low) low)
  have l := mix_member sm recip (residue hp (X^d)) mode
  rw [mix_sub] at l
  have link := modByMonic_eq_of_dvd_sub hp l
  have e : pack P.natDegree V.coeff = V := by
    ext j
    exact pack_zeros _ (short_rem hp (X^d)) j
  change mix n (X^d) mode %ₘ P = _
  rw [← link,← e,pack,mix_sum,rems hp]
  exact sum_congr rfl fun i _ => by rw [mix_scale,zscale hp]; rfl

end Input

end
end LocalXII
