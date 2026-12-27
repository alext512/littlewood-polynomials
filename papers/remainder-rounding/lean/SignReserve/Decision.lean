import SignReserve.Queries

namespace SignReserve
open Finset Polynomial

/-- An arithmetic algorithm relative only to signed integer determinant
and a Boolean oracle on integer linear programs. -/
def decideRun {r n : ℕ} (Q : Query) (D : DetZ) (c : ℕ → ℤ)
    (V : ℕ → ZV r) (d q : ℕ) (size : r ≤ n)
    (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r) :=
  run c V d q size (D (Fin r)) (innerSolver Q D d (width d q n))
    (outerSolver Q D r) B p a

noncomputable section

def QuestionBounds (L G : ℤ[X]) (d q n : ℕ) (size : G.natDegree ≤ n)
    (Q : Query) (D : DetZ) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV G.natDegree) :=
  let V := column G
  let w := width d q n
  let D0 := D (Fin G.natDegree)
  let A := chooseBasis d size (volumeScore D0 V)
  let U := range n \ ((prepare L.coeff d q B A).mask ∪ B)
  let x := net V B p a
  let e := rounded (outerSolver Q D G.natDegree) V U x
  let v := half (net V U e x)
  let R := stencil L.coeff d w
  let z := fun (u : Fin (depth d q n+1)) (i : Option (Fin G.natDegree)) =>
    baseline D0 V q u (origin d q A u i) w (amount D0 V d q A v u i)
  Budget Q univ (fun i : ↥U => restrictTo V U i) x (outerKeys U) n d (rhsBits d n) ∧
  (∀ u i, Budget Q (boundedRows _ w) (augmented R (bound d w)) (z u i)
    (innerKeys d w) (n+n) n (lpBits d n)) ∧
  (outsideQuestions Q V U x).length +
    (∑ u, ∑ i, (insideQuestions Q R (z u i) (bound d w)).length) ≤
    2*n+(n+1)*((d+1)*(2*(n+n)))

variable {L G : ℤ[X]} {d q n : ℕ} {Q : Query} {D : DetZ}
    {B : Finset ℕ} {p : ℕ → ℤ} {a : ZV G.natDegree}

theorem reduction (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    (cq : ExactQuery Q) (cd : ExactDet D) (size : G.natDegree ≤ n)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n a)
    (input : Box (column G)
      (range n \ ((ready L.coeff (column G) d q size (D (Fin G.natDegree)) B).mask ∪ B)) 1
      (toR (net (column G) B p a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) :
    Output (column G) n B p a (decideRun Q D L.coeff (column G) d q size B p a) ∧
    Certified L G d q n size (D (Fin G.natDegree)) (innerSolver Q D d (width d q n))
      (outerSolver Q D G.natDegree) B p a ∧ QuestionBounds L G d q n size Q D B p a := by
  have s := scale_of h g pr lo hi long
  have det : IsDet (D (Fin G.natDegree)) := cd _
  have ok := certified h g pr lo hi bs long det (inner_exact cq cd d (width d q n))
    (outer_exact cq cd _) size bits odd input
  refine ⟨ok.1,ok,?_⟩
  let V := column G
  let A := chooseBasis d size (volumeScore (D (Fin G.natDegree)) V)
  let U := range n \ ((prepare L.coeff d q B A).mask ∪ B)
  have ext := outside_budget g h Q (show U ⊆ range n from sdiff_subset) ok.2.2.2.1
  have ins := fun u i => (ok.2.2.2.2.2.2.2.2.2.2.1 u i).inside_budget Q
  exact ⟨ext,ins,query_count s Q _ _ _ _ _ _ ext ins⟩

end
end SignReserve
