import LocalXII.NetRatio
import SignReserve.Round

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
def grain (d : ℕ) := d*(d+1)+1

theorem overlap (k t : ℕ) :
    ((antidiagonal k).filter (fun ij => ij.2 < t)).card ≤ t := by
  refine (le_trans ?_ (card_range t).le)
  apply card_le_card_of_injOn Prod.snd
  · intro ij hij
    exact mem_range.mpr (mem_filter.mp hij).2
  · rintro ⟨i,j⟩ h₁ ⟨a,b⟩ h₂ h
    obtain e := mem_antidiagonal.mp (mem_filter.mp h₁).1
    obtain e' := mem_antidiagonal.mp (mem_filter.mp h₂).1
    simp only at h e e'
    exact Prod.ext (by dsimp; omega) h

theorem product_cost (A : ℝ[X]) (P : ℤ[X]) (k : ℕ)
    (len : P.natDegree < grain d) (small : ∀ i, |(P.coeff i : ℝ)| ≤ 1) :
    |(A * SignReserve.lifts ℝ P).coeff k -
      (SignReserve.lifts ℝ (roundPoly A * P)).coeff k| ≤ grain d := by
  rw [show SignReserve.lifts ℝ (roundPoly A * P) =
      SignReserve.lifts ℝ (roundPoly A) * SignReserve.lifts ℝ P
        from Polynomial.map_mul _,← coeff_sub,← sub_mul,coeff_mul]
  let T := (antidiagonal k).filter (fun ij => ij.2 < grain d)
  rw [← sum_subset (show T ⊆ antidiagonal k from filter_subset _ _) ?_]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ T, (1:ℝ) := by
        apply sum_le_sum
        intro x _
        rw [abs_mul,lift_coeff]
        exact (mul_le_mul (round_coeff _ _) (small x.2) (abs_nonneg _) zero_le_one).trans
          (by simp)
      _ ≤ grain d := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast overlap k (grain d)
  · intro x hx hn
    have le : grain d ≤ x.2 := le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩)
    rw [lift_coeff,coeff_eq_zero_of_natDegree_lt (len.trans_le le),Int.cast_zero,mul_zero]

end Sampling

end
end LocalXII
