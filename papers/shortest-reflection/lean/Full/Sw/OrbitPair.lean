import Sw.OrbitUnit

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Conjugates
open Edge

variable {p j d e n t i : ℕ} {A B : ℤ[X]} {ζ : ℂ}

theorem paired (pe : 0 < e) (d : ℕ) :
    size d (phi e) =
      ∏ z ∈ primitiveRoots d ℂ, ∏ w ∈ primitiveRoots e ℂ, ‖z-w‖ := by
  rw [size,value,Complex.norm_prod]
  apply prod_congr rfl
  intro z _
  have f : aeval z (phi e) = (cyclotomic e ℂ).eval z := by
    rw [← map_cyclotomic e (Int.castRingHom ℂ),eval_map]
    rfl
  haveI : NeZero e := ⟨pe.ne'⟩
  rw [f,cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp e pe.ne'),
    eval_prod,Complex.norm_prod]
  exact prod_congr rfl fun w _ => by rw [eval_sub,eval_X,eval_C]

theorem swap (pd : 0 < d) (pe : 0 < e) :
    size d (phi e) = size e (phi d) := by
  rw [paired pe,paired pd,prod_comm]
  exact prod_congr rfl fun w _ => prod_congr rfl fun z _ => norm_sub_rev _ _

theorem unrelated (pd : 0 < d) (pe : 0 < e) (n₁ : ¬d ∣ e) (n₂ : ¬e ∣ d) :
    size d (phi e) = 1 := by
  have h := incomparable pe pd n₂ n₁
  apply unit pd
  simpa only [Pays,Nat.cast_one,map_one,LocalDiv] using h

end Conjugates

end
end Shortest.Frequency
