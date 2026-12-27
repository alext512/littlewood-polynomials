import LocalXII.BoundBlock
import SignReserve.Work
import SignReserve.RecoveryBits

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {A : ι → κ → ℤ} {y : κ → ℤ} {X₀ : ι → ι → ℤ}

/-- Count a sign, a unary digit count with a terminator, and that many
binary digits. Include one magnitude bit even at zero. -/
def scalar (x : ℤ) := 2 * (Nat.log 2 x.natAbs + 1) + 2

/-- Two unary dimensions, one mask bit per variable and two framing bits.
The rows include their right hand sides. -/
def lp (A : ι → κ → ℤ) (y : κ → ℤ) :=
  4 + 2*Fintype.card ι + Fintype.card κ + ∑ j, (scalar (y j) + ∑ i, scalar (A i j))

/-- Include the scalar reply, one unary dimension and three framing bits. -/
def det (X₀ : ι → ι → ℤ) (value : ℤ) :=
  4 + Fintype.card ι + scalar value + ∑ i, ∑ j, scalar (X₀ i j)

theorem scalar_small {x : ℤ} (hx : |x| ≤ 2^b) : scalar x ≤ 2*(b+1)+2 := by
  have cap : x.natAbs ≤ 2^b := by
    exact_mod_cast (show (x.natAbs:ℤ) ≤ 2^b by rwa [Int.natCast_natAbs])
  have le := Nat.log_mono_right (b:=2) cap
  rw [Nat.log_pow (by decide : 1 < 2)] at le
  unfold scalar
  omega

theorem scalar_encoded {x : ℤ} (hx : |x| ≤ 2^b) (bound : b ≤ 2*e) :
    scalar x ≤ (e+2)^3 := by
  refine (scalar_small hx).trans ?_
  nlinarith [Nat.zero_le (e^3)]

theorem square_add {u v : ℕ} (a : u ≤ (e+2)^j) (b : v ≤ (e+2)^j) :
    u+v ≤ (e+2)^(j+1) := by
  rw [pow_succ']
  exact (Nat.add_le_add a b).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega))

end Requests

end
end LocalXII
