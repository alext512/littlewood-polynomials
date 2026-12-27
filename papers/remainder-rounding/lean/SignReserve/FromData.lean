import SignReserve.Whole
import SignReserve.Reference

namespace SignReserve
open Finset Polynomial
variable {d n q r : ℕ} {L G : ℤ[X]} {Q : Query} {D : DetZ} {B : Finset ℕ}

/-- A total, finite reference function. For efficiency the two named
routines may be replaced by any exact decision LP and determinant implementations. -/
def signWord (d n : ℕ) (l : Fin (d+1) → ℤ) (B : Finset ℕ) (p : Fin n → ℤ)
    (a : Fin r → ℤ) : List ℤ := word refQuery refDet d n l B p a

def correctionSet (d n : ℕ) (l : Fin (d+1) → ℤ) (B : Finset ℕ) :=
  fixedSites refQuery refDet d n l B

theorem substitutes (cq : ExactQuery Q) (cd : ExactDet D) :
    (fixedSites Q D = correctionSet) ∧ (∀ r, @word r Q D = @signWord r) :=
  same_word cq cd refQuery_exact refDet_exact

/-- No inputs from a linear solver, no prior data on G, no auxiliary real
representatives in the returned list. The prime is only used in the hypotheses
and bounds. It is not an argument of correctionSet or signWord. -/
theorem from_data (h : Signed L d) :
    ∃! G, GcdOf L d G ∧ ∀ (n : ℕ) (B : Finset ℕ), B ⊆ range n →
    ∀ q : ℕ, q.Prime → d < q → q ≤ 2*d → 16*d^2*(J d q n+B.card+1) ≤ n →
    let S := correctionSet d n (data L d) B
    Works (column G) d n (J d q n) B S ∧
    ∀ p : Fin n → ℤ, (∀ i ∈ B, Bit (pad p i)) →
    ∀ a : Fin G.natDegree → ℤ, OddOn (column G) n a →
    (Box (column G) (range n \ (S ∪ B)) 1 (toR (net (column G) B (pad p) a)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR a)) →
    let w := signWord d n (data L d) B p a
    w.length = n ∧ (∀ i < n, w[i]? = some 1 ∨ w[i]? = some (-1)) ∧
    (∀ i ∈ B, w[i]? = some (pad p i)) ∧
    ∀ j, ∑ i ∈ range n, (w[i]?.getD 0) * column G i j = a j := by
  obtain ⟨G,g,unique⟩ := h.gcd
  refine ⟨G,⟨g,?_⟩,fun _ e => unique _ e.1⟩
  intro n B bs q pr lo hi long S
  exact ⟨(corrector h g pr lo hi bs long refQuery_exact refDet_exact).1,
    word_correct h g pr lo hi bs long refQuery_exact refDet_exact⟩

end SignReserve
