import LocalXII.RequestSite
import LocalXII.ImageAcceptance

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
open Backend Schedule
variable {fee : ℕ → ℕ} {x : Data} {oracle : ℕ → Vec G} {r : Vec G}
open Spec Direct

def BothStages (n k : ℕ) (mode : Option ℤ) (L : ℤ[X]) (e : ℕ) :=
  let J := Direct.normal L
  let G := greatest J J.natDegree
  let w := Direct.width J.natDegree (1/2)
  let D := max (D₀ k) L.natDegree
  Invoice J G J.natDegree w n D mode (finalBook G n k D mode)
    (feedback G n k mode (initialBook n k mode)) e

theorem pair_invoice (ledger : PairLedger n k mode L e) :
    BothStages n k mode L e := by
  obtain ⟨p,_,_,_,_,_,_,u,le⟩ := ledger
  apply invoice p.normalized p.divisor u
  intro i hi
  exact (Nat.le_add_left _ _).trans (le i hi).2

set_option exponentiation.threshold 5000 in
theorem part_e :
    ∃ c : ℕ, ∀ {n k : ℕ} {mode : Option ℤ} {L : ℤ[X]},
      0 < k → k < Spec.T n → Relation L (k+1) → RightSign mode k →
      required k L.natDegree n ≤ n →
      Reader.Returns n k mode L ∧ BothStages n k mode L ((L.natDegree + digits n + 2)^c) := by
  obtain ⟨c,p⟩ := Reader.partE
  refine ⟨c,?_⟩
  intro n k mode L hk cond rel sg len
  obtain ⟨done,bill⟩ := p hk cond rel sg len
  exact ⟨done,pair_invoice bill⟩

end Requests

end
end LocalXII
