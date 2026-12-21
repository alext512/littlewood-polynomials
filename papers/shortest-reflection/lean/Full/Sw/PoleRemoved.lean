import Sw.PoleRates

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

abbrev cast (A : ℤ[X]) := A.map (Int.castRingHom ℂ)
def removed (d : ℕ) (z : ℂ) := cast (phi d) /ₘ (X-C z)

theorem at_cast (F : ℤ[X]) (z : ℂ) : (cast F).eval z = aeval z F := by
  rw [cast,eval_map]
  rfl

theorem removed_id (hd : 0 < d) (prim : IsPrimitiveRoot z d) :
    (X-C z)*removed d z = cast (phi d) := by
  rw [removed,mul_divByMonic_eq_iff_isRoot,IsRoot.def,at_cast]
  exact (point hd prim).mp (dvd_refl _)

theorem derivative_at (hd : 0 < d) (prim : IsPrimitiveRoot z d) :
    (removed d z).eval z = slope d z := by
  have g : derivative (cast (phi d)) = cast (derivative (phi d)) := by
    rw [cast,cast,derivative_map]
  rw [slope,←at_cast,←g,←removed_id hd prim,derivative_mul]
  simp

def deleted (d b : ℕ) (F : ℤ[X]) (z : ℂ) :=
  removed d z * cast (phi d^b * F)

theorem deleted_id (hd : 0 < d) (prim : IsPrimitiveRoot z d) (F : ℤ[X]) (b : ℕ) :
    (X-C z)*deleted d b F z = cast (phi d^(b+1)*F) := by
  rw [deleted,←mul_assoc,removed_id hd prim,pow_succ',mul_assoc,cast,cast,cast,←Polynomial.map_mul]

theorem deleted_run (d b : ℕ) (F : ℤ[X]) (z : ℂ) (a : Seq ℂ) :
    aeval jump (deleted d b F z) a = aeval jump (removed d z) (top d b F a) := by
  rw [deleted,map_mul,Module.End.mul_apply,cast,agrees,act_mul,top]

end Poles

end
end Shortest.Frequency
