import XII.BinaryRows
import XII.Storage

/-! One finite integer test of the actual remainder and the combined polynomial bit budget. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {n k : ℕ} {a : Bool} {c : ℝ} {R : ℤ[X]}

def run (n k d : ℕ) (a : Bool) (R E : ℕ → ℤ) (M : ℕ → ℕ → ℤ) : Bool :=
  decide (∀ i < k, ∑ j ∈ range d, R j*(j.choose i:ℤ) = 0) &&
  decide (a = true → ∀ i < d, ∑ j ∈ range d,
    R j*((-1:ℤ)^k*M (n-1-j) i) = R i) &&
  eliminate d (fun i => R i - E i)
    (fun i j => M j i + if a then (-1:ℤ)^k * M (n-1-j) i else 0)

noncomputable def test (n k : ℕ) (a : Bool) (R : ℤ[X]) :=
  run n k (modulus n k).natDegree a R.coeff (center n k a %ₘ modulus n k).coeff
    (coord (modulus n k))

theorem test_iff (n k : ℕ) (a : Bool) (R : ℤ[X]) :
    test n k a R = true ↔ arithmeticTest n k a R := by
  simp only [test,run,Bool.and_eq_true,decide_eq_true_eq,eliminate_iff,arithmeticTest,
    column,sub_sub,and_assoc]

theorem check_remainder (h : Guards n k) (hc : c ≤ 1) :
    Test n k a c ↔ ∃ R : ℤ[X], R.natDegree < (modulus n k).natDegree ∧
      Size (digitBound n k) R ∧ test n k a R = true ∧ RealImage n k c R := by
  simp only [test_iff]
  exact bounded_test h hc

theorem space (h : Guards n k) :
    let b : ℝ := 2048*(16*(k:ℝ)^2)*Real.log n
    (bitsAllocated n k : ℝ) + eliminationBits (modulus n k).natDegree ≤
      128*(16*(k:ℝ)^2+1)^2 * (b+1) * (5*b+9) + (16*(k:ℝ)^2+1)^3 :=
  add_le_add h.space (by exact_mod_cast elimination_space h.toRange)

end
end XII.Binary
