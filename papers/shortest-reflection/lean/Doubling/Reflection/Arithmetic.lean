import Reflection.Bounds
import Mathlib.Data.Nat.Totient

open Finset
namespace Reflection

/-- Phi(3^i) for the numerical comparisons, with i positive. -/
def phi3 (i : ℕ) := 2*3^(i-1)

theorem phi3_spec {i : ℕ} (hi : 0 < i) : phi3 i = Nat.totient (3^i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), phi3]
  simp [Nat.mul_comm]

/-- The arithmetic in (15), also at the first prohibited order.
No valuation assertion is contained in this identity. -/
def lower_cost (a : ℕ) := ∑ j ∈ range a, phi3 (j+1) * (3^(8-(j+1))-1)

theorem eq12 (u : ℕ) (hu : 0 < u) :
    let m := 3^7
    let k := 2*m*u
    let H := k+m-2
    k-1 + lower_cost 7 = k-1 + 7*phi3 8 - (m-1) ∧
    k-1 + lower_cost 7 = (u+6)*phi3 8 + m ∧
    H+1 + lower_cost 7 = (u+7)*phi3 8 := by
  have v : lower_cost 7 = 7*4374 - 2186 := by decide
  simp only [v, phi3]
  omega

theorem eq32 (u : ℕ) :
    let m := 3^7
    let l := m/3
    let H := 2*m*u+m-2
    H + lower_cost 6 + 2*(7*phi3 7-l) = (3*u+31)*phi3 7 + 2*l-1 := by
  have v : lower_cost 6 = 6*4374 - 728 := by decide
  simp only [v, phi3]
  omega

/-- Constants in (3) and counts of requests in the interval. -/
theorem orders :
    let k := 2*3^7*38587
    let H := k+3^7-2
    k = 168779538 ∧ H = 168781723 ∧ H-(k-1)+1 = 2187 ∧
    (H/2 - (k-2)/2) = 1093 ∧ H+1-(k-1) - 1093 = 1094 := by decide

end Reflection
