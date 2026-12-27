import XII.IntegerTables

/-! A storage layout in the integer bit model and injective signed encoding. -/
namespace XII.Binary
open Finset Filter Polynomial Arithmetic
open scoped Topology
section

variable {d n k : ℕ}

/-- A sign bit and a magnitude below 2^m. -/
def storeZ (n k : ℕ) (u : {z : ℤ // fits n k z}) : Bool × Fin (2^magnitude n k) :=
  (decide (u.val < 0),⟨u.val.natAbs,by
    have hu := u.property
    unfold fits at hu
    exact_mod_cast (show (u.val.natAbs:ℤ) < 2 ^ magnitude n k by
      rwa [Int.natCast_natAbs])⟩)

theorem storeZ_injective (n k : ℕ) : Function.Injective (storeZ n k) := by
  intro u v he
  have ha := congrArg Prod.fst he
  have hb := congrArg (fun p => p.2.val) he
  simp only [storeZ,decide_eq_decide] at ha
  change u.val.natAbs = v.val.natAbs at hb
  apply Subtype.ext
  omega

/-- Two banks for the (2d+1)-by-d short table, Pascal data, two banks
of columns, input and center vectors, subsums, monomial products and
counters. Each binary level can keep eight vectors and loop variables. -/
def cells (d l : ℕ) :=
  2*(2*d+1)*d + (d+1)^2 + 2*d^2 + 8*(d+1) + 4*(d+1)^2 + 24 +
    (l+1)*(8*d+16)

theorem room (d l : ℕ) : cells d l ≤ 128*(d+1)^2*(l+1) := by
  unfold cells
  ring_nf
  omega

noncomputable def storedBits (n k : ℕ) := cells (modulus n k).natDegree (Nat.clog 2 (n+1)) *
  (magnitude n k+1) + eliminationBits (modulus n k).natDegree

theorem bit_bound (h : Guards n k) :
    let b : ℝ := 2048*(16*(k:ℝ)^2)*Real.log n
    (storedBits n k : ℝ) ≤
      128*(16*(k:ℝ)^2+1)^2 * (b+1) * (5*b+9) + (16*(k:ℝ)^2+1)^3 := by
  have ht := Nat.mul_le_mul_right (magnitude n k+1)
    (room (modulus n k).natDegree (Nat.clog 2 (n+1)))
  refine le_trans ?_ (space h)
  rw [storedBits,Nat.cast_add]
  exact add_le_add (by exact_mod_cast ht) le_rfl

end
end XII.Binary
