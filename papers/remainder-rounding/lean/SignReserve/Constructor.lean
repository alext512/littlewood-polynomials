import SignReserve.Tickets
import SignReserve.Search
import SignReserve.Main

namespace SignReserve
open Finset Polynomial

variable {L G : ℤ[X]} {d r n q : ℕ} {B : Finset ℕ} {A : Fin r → Fin n}

def chooseBasis (d : ℕ) (size : r ≤ n) (score : (Fin r → Fin n) → ℤ) :=
  swapLoop score (volBits d r n) (firstSites size)

/-- Reserve constructor with integer data. Only an absolute determinant oracle
is needed here. There are no real samples or linear programs in this step. -/
def makeLayout (w : ℕ → ℤ) (d q : ℕ) (B : Finset ℕ) (size : r ≤ n)
    (score : (Fin r → Fin n) → ℤ) :=
  prepare w d q B (chooseBasis d size score)

theorem prepare_ok (h : Signed L d) (g : GcdOf L d G) (s : Scale d G.natDegree q n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (A : Fin G.natDegree → Fin n) :
    Valid (column G) d n B (ticketSite d q A) (tickets d G.natDegree q n)
      (prepare L.coeff d q B A) :=
  install_spec h g (ticketSite d q A) (fun t => site_lt s A t.1) _ (tickets_once _ _ _ _)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add_right (tickets_cost s) B.card) 1)).trans long)

theorem Valid.emit_ok {T : Layout (Ticket d r q n)} {V : ℕ → ZV r}
    (ok : Valid V d n B (ticketSite d q A) (tickets d r q n) T)
    {c : Slot d r q n → ℤ} (cap : ∀ i, |c i| ≤ (copies d q n:ℤ)) :
    (∀ i ∈ T.mask, Bit (SignReserve.emit T c i)) ∧ ∑ i ∈ T.mask, SignReserve.emit T c i • V i =
      (2:ℤ) • ∑ t, c t • V (site d q A t) := by
  obtain ⟨b,e⟩ := ok.emit (ticketBits c) (fun _ _ => digit_bit ..)
  exact ⟨b,e.trans (ticket_sum V A c cap)⟩

theorem prepared_works (h : Signed L d) (g : GcdOf L d G) (s : Scale d G.natDegree q n)
    (bs : B ⊆ range n) (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    {A : Fin G.natDegree → Fin n} (b : Spanner (column G) A) :
    Works (column G) d n (J d q n) B (prepare L.coeff d q B A).mask := by
  have built := prepare_ok h g s long A
  refine works_of_reserve h g bs long built.sites built.apart
    (built.count.trans (tickets_cost s)) (fun v light => ?_)
  obtain ⟨c,cap,eq⟩ := coefficients g h s b light
  have out := built.emit_ok (c:=c)
    (fun i => (cap i).trans (Int.ofNat_le.mpr s.capacity.2))
  exact ⟨_,out.1,out.2.trans (congrArg ((2:ℤ) • ·) eq)⟩

theorem makeLayout_works (h : Signed L d) (g : GcdOf L d G)
    (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n)
    {score : (Fin G.natDegree → Fin n) → ℤ}
    (correct : ∀ A, score A = scoreZ (column G) A) :
    Works (column G) d n (J d q n) B
      (makeLayout L.coeff d q B (scale_of h g pr lo hi long).enough score).mask := by
  rw [funext correct]
  exact prepared_works h g (scale_of h g pr lo hi long) bs long (search g h _)

end SignReserve
