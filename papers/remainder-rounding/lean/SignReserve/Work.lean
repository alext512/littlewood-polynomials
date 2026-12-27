import SignReserve.FromData

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Count one complete tabulation of the degree tests, the pins for the
actual gcd, the exterior pin program and the pin programs on all windows. -/
def lpCount (L G : ℤ[X]) (d n : ℕ) (size : G.natDegree ≤ n)
    (Q : Query) (D : DetZ) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV G.natDegree) :=
  let q := firstPrime d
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
  (range (d+1)).card +
    (queryList Q ∅ (design L.coeff d G.natDegree)
      (unitAt (W d) G.natDegree) (checkKeys d G.natDegree)).length +
    ((outsideQuestions Q V U x).length +
      ∑ u, ∑ i, (insideQuestions Q R (z u i) (bound d w)).length)

def lpLimit (d n : ℕ) :=
  d+1+2*((d+2)*(4*(d+1)^2)+d)+(2*n+(n+1)*((d+1)*(2*(n+n))))

variable {L G : ℤ[X]} {d n q : ℕ} {Q : Query} {D : DetZ} {B : Finset ℕ}
    {p : ℕ → ℤ} {a : ZV G.natDegree}

/-- Include every candidate degree. Both the unmodified matrix and the
right hand side of a degree question have entries of absolute value ≤ 1. -/
theorem first_limits (h : Signed L d) (Q : Query) {t : ℕ} (ht : t ≤ d) :
    (∀ i j, |design L.coeff d t i j| ≤ 1) ∧ (∀ j, |unitAt (W d) t j| ≤ 1) ∧
    Budget Q ∅ (design L.coeff d t) (unitAt (W d) t) (checkKeys d t)
      (designWidth d) (W d) 0 := by
  refine ⟨?_,?_,design_budget Q h ht⟩
  · rintro (i|i) j
    · rw [design]
      exact_mod_cast shift_small h i j
    · simp only [design,unitAt]
      split <;> simp
  · intro j
    unfold unitAt
    split <;> simp

theorem full_schedule (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (cq : ExactQuery Q) (cd : ExactDet D)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n a)
    (input : Box (column G) (range n \ (fixedSites Q D d n (data L d) B ∪ B)) 1
        (toR (net (column G) B p a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) :
    Output (column G) n B p a (construct Q D d n (data L d) B p (pad a)) ∧
    ∃ size : G.natDegree ≤ n,
      lpCount L G d n size Q D B p a ≤ lpLimit d n ∧
      QuestionBounds L G d (firstPrime d) n size Q D B p a ∧
      (∀ t ≤ d, Budget Q ∅ (design L.coeff d t) (unitAt (W d) t)
        (checkKeys d t) (designWidth d) (W d) 0) := by
  obtain ⟨out,size,_,ok⟩ := (corrector h g pr lo hi bs long cq cd).2 p bits a odd input
  refine ⟨out,size,?_,ok,fun _ e => (first_limits h Q e).2.2⟩
  have num := (design_budget Q h (g.rank h).2).2.2.1
  exact Nat.add_le_add (Nat.add_le_add (card_range _).le num) ok.2.2

end
end SignReserve
