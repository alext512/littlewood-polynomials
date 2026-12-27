import SignReserve.Search
import Mathlib.Data.Rat.Floor

namespace SignReserve
open Finset

abbrev DetFn (r : ℕ) := (Fin r → ZV r) → ℤ

variable {r n : ℕ} {D : DetFn r}

/-- The exact signed integer determinant. -/
def IsDet (D : DetFn r) := ∀ U, D U = (Matrix.of U).det

def coords (D : DetFn r) (U : Fin r → ZV r) (y : ZV r) (i : Fin r) : ℚ :=
  (D (Function.update U i y):ℚ) / (D U:ℚ)

def sample (V : ℕ → ZV r) (p : Fin r → ℕ) (i : Fin r) := V (p i)

def volumeScore (D : DetFn r) (V : ℕ → ZV r) (A : Fin r → Fin n) :=
  |D (sample V fun i => A i)|

theorem IsDet.score (c : IsDet D) (V : ℕ → ZV r) (A : Fin r → Fin n) :
    volumeScore D V A = scoreZ V A := by
  rw [volumeScore,c]
  rfl

noncomputable section

def rows (U : Fin r → ZV r) : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i => toR (U i)

theorem rows_update (U : Fin r → ZV r) (y : ZV r) (i : Fin r) :
    rows (Function.update U i y) = (rows U).updateRow i (toR y) := by
  ext j k
  by_cases eq : j = i
  · subst j
    simp [rows]
  · simp [rows,Matrix.updateRow,Function.update_of_ne eq,eq]

theorem rows_det {U : Fin r → ZV r} (ind : LinearIndependent ℝ (fun i => toR (U i))) :
    (rows U).det ≠ 0 := by
  let I : Matrix (Fin r) (Fin r) ℝ := 1
  choose z hz using fun i => basis_expansion ind (I i)
  have eq : Matrix.of z * rows U = 1 := by
    ext i j
    change (Matrix.of z * rows U) i j = I i j
    rw [Matrix.mul_apply,← hz i,sum_apply]
    rfl
  have one := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_one] at one
  exact right_ne_zero_of_mul_eq_one one

theorem IsDet.coefs (c : IsDet D) {U : Fin r → ZV r} (det : (rows U).det ≠ 0)
    {z : RV r} {y : ZV r} (eq : ∑ i, z i • toR (U i) = toR y) (i : Fin r) :
    (coords D U y i : ℝ) = z i := by
  have cast (A : Fin r → ZV r) : (D A:ℝ) = (rows A).det := by
    rw [c,Int.cast_det]
    rfl
  rw [coords,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,cast,cast,div_eq_iff det,rows_update,←eq]
  exact (rows U).det_updateRow_sum i z

theorem IsDet.expansion (c : IsDet D) {U : Fin r → ZV r}
    (ind : LinearIndependent ℝ (fun i => toR (U i))) (y : ZV r) :
    ∑ i, (coords D U y i:ℝ) • toR (U i) = toR y := by
  obtain ⟨z,hz⟩ := basis_expansion ind (toR y)
  simp only [c.coefs (rows_det ind) hz,hz]

end
end SignReserve
