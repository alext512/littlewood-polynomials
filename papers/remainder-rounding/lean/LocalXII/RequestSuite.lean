import LocalXII.RequestDesign

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {fee : ℕ → ℕ} {B : Finset ℕ} {p : ℕ → ℤ} {v : ZV G.natDegree}

def suite (fee : ℕ → ℕ) (L G : ℤ[X]) (d n : ℕ) (size : G.natDegree ≤ n)
    (Q : Query) (D : DetZ) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV G.natDegree) :=
  let q := firstPrime d
  let V := column G
  let w := width d q n
  let D0 := D (Fin G.natDegree)
  let A := chooseBasis d size (volumeScore D0 V)
  let U := range n \ ((prepare L.coeff d q B A).mask ∪ B)
  let x := net V B p a
  let e := rounded (outerSolver Q D G.natDegree) V U x
  let v := SignReserve.half (net V U e x)
  let R := stencil L.coeff d w
  let z := fun (u : Fin (depth d q n+1)) (i : Option (Fin G.natDegree)) =>
    baseline D0 V q u (origin d q A u i) w (amount D0 V d q A v u i)

  degrees fee Q D L G d + (solver fee Q D univ (fun i : ↥U => restrictTo V U i) x (outerKeys U) +
    ∑ u, ∑ i, solver fee Q D (boundedRows _ w) (augmented R (bound d w)) (z u i) (innerKeys d w))

theorem price_suite (h : Signed L d) (g : GcdOf L d G) (cd : ExactDet F)
    {size : G.natDegree ≤ n} (bound : QuestionBounds L G d (firstPrime d) n size Q F B p v)
    (budget : decoder d n ≤ e) (charge : ∀ i, fee i ≤ i^a) :
    suite fee L G d n size Q F B p v ≤ (e+2)^(7*a+7) := by
  obtain ⟨leD,leN,x,y,z⟩ := sizes budget
  have dep : Fintype.card (Fin (depth d (firstPrime d) n+1)) ≤ e := by
    have le : depth d (firstPrime d) n ≤ n := (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)
    rw [Fintype.card_fin]; omega
  have amount : Fintype.card (Option (Fin G.natDegree)) ≤ e := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  apply square_add (j:=7*a+6)
  · exact (degree_bound h g cd x leD charge).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · apply square_add (j:=7*a+5)
    · exact (price_solve bound.1 y cd charge).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    · apply column_pay (j:=7*a+4) dep
      intro u
      apply column_pay (j:=7*a+3) amount
      intro i
      exact price_solve (bound.2.1 u i) z cd charge

end Requests

end
end LocalXII
