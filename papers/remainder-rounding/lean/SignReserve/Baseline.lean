import SignReserve.Image
import SignReserve.Coordinates

namespace SignReserve
open Finset Polynomial
variable {r n q d w : ℕ}

def gridValue (V : ℕ → ZV r) (q u a : ℕ) (z : ZV w) :=
  ∑ i, z i • V (grid q u a i)

def baseline (D : DetFn r) (V : ℕ → ZV r) (q u a w : ℕ) (x : ZV r) : ZV w :=
  fun i => pad (r:=r) (fun j => ⌊coords D (sample V (block r q u a)) x j⌋) i.val

variable {L G : ℤ[X]} {D : DetFn G.natDegree}

/-- With power-basis coordinates the first solve is exact over the integers.
Rounding is used here as a total conversion, with zero fractional part. -/
theorem baseline_value (g : GcdOf L d G) (h : Signed L d)
    (cd : IsDet D) (pr : q.Prime) (lo : d < q) (u a : ℕ) (size : G.natDegree ≤ w)
    {x : ZV G.natDegree} {z : ZV w} (eq : gridValue (column G) q u a z = x) :
    gridValue (column G) q u a (baseline D (column G) q u a w x) = x := by
  obtain ⟨c,rep⟩ := first_block g h pr lo u a size z
  have rep' : (∑ i, c i • column G (block _ q u a i)) = x := rep.trans eq
  have eq' := congrArg toR rep'
  simp only [toR_sum,toR_smul] at eq'
  let U := sample (column G) (block G.natDegree q u a)
  have ind : LinearIndependent ℝ (fun i => toR (U i)) := block_independent g h pr lo u a
  have exactZ (i) : ⌊coords D U x i⌋ = c i := by
    have e : (coords D U x i:ℝ) = (c i:ℝ) := cd.coefs (rows_det ind) (z:=toR c) eq' i
    rw [← Rat.floor_cast (α:=ℝ),e,Int.floor_intCast]
  change ∑ i : Fin w, pad (fun j => ⌊coords D U x j⌋) i.val • column G (grid q u a i) = x
  rw [funext exactZ]
  have ok := (pad_sum (V:=fun i => column G (grid q u a i)) size c).trans rep'
  rwa [← Fin.sum_univ_eq_sum_range] at ok

end SignReserve
