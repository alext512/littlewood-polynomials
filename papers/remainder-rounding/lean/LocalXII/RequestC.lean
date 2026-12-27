import LocalXII.RequestSuite

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
variable {fee : ℕ → ℕ} {B : Finset ℕ} {p : ℕ → ℤ} {v : ZV G.natDegree}

theorem reserve (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime)
    (lo : d < q) (hi : q ≤ 2*d) (bs : B ⊆ range n)
    (long : 16*d^2*(J d q n+B.card+1) ≤ n) (cq : ExactQuery Q) (cd : ExactDet F)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn (column G) n v)
    (charge : ∀ i, fee i ≤ i^e)
    (hit : Box (column G) (range n \ (fixedSites Q F d n (data L d) B ∪ B)) 1
        (toR (net (column G) B p v)) ∨
      Box (column G) (range n) (allowance d n (J d q n) B.card) (toR v)) :
    Output (column G) n B p v (construct Q F d n (data L d) B p (pad v)) ∧
    ∃ size : G.natDegree ≤ n,
      suite fee L G d n size Q F B p v ≤ (decoder d n+2)^(7*e+7) := by
  obtain ⟨out,size,_,ok,_⟩ := full_schedule h g pr lo hi bs long cq cd bits odd hit
  exact ⟨out,size,price_suite h g cd ok le_rfl charge⟩

end Requests

end
end LocalXII
