import SignReserve.Decision
import SignReserve.Statement

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- This specifies a function on all systems, feasible and infeasible.
It requests only a truth value and never a selected real point. -/
theorem unique_query : ∃! Q, ExactQuery Q := by
  classical
  let Q : Query := fun _ _ _ _ _ _ B A y => decide (∃ z, Mixed B A y z)
  have cq : ExactQuery Q := by
    intro ι κ _ _ _ _ B A y
    exact decide_eq_true_iff
  refine ⟨Q,cq,?_⟩
  intro P cp
  funext ι κ _ _ _ _ B A y
  exact Bool.eq_iff_iff.mpr ((cp _ _ B A y).trans (cq _ _ B A y).symm)

theorem unique_det : ∃! D, ExactDet D := by
  refine ⟨fun _ _ _ A => (Matrix.of A).det,fun _ _ _ _ => rfl,?_⟩
  intro D cd
  funext ι _ _ A
  exact cd ι A

/-- No choices of LP points or ties by the backends affect the algorithm. -/
theorem independent_backend {Q P : Query} {D T : DetZ}
    (cq : ExactQuery Q) (cp : ExactQuery P) (cd : ExactDet D) (ct : ExactDet T) :
    ∀ r n, @decideRun r n Q D = @decideRun r n P T := by
  intro r n
  rw [unique_query.unique cq cp,unique_det.unique cd ct]

end
end SignReserve
