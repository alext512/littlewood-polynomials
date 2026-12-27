import LocalXII.RequestC
import LocalXII.ReadD

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
open Backend Schedule
variable {fee : ℕ → ℕ} {x : Data} {oracle : ℕ → Vec G} {r : Vec G}

def window (fee : ℕ → ℕ) (Q : Query) (F : DetZ) (L G : ℤ[X]) (d w n i : ℕ)
    (mode : Option ℤ) (t x y : Vec G) (cap : ℕ) : Prop :=
  let a := ask w n i mode 0
  let b := ask w n i mode 1
  let T := boundary G mode (extent n mode) t
  let B := localFix (overrideSet n mode) a (b-a)
  let f := fun j => overrideBit n mode (a+j)
  let v := localTarget G a (T a x) (T b y)
  ∃ size : G.natDegree ≤ b-a, suite fee L G d (b-a) size Q F B f v ≤ cap

def Invoice (L G : ℤ[X]) (d w n D : ℕ) (mode : Option ℤ) (x : Data)
    (oracle : ℕ → Vec G) (e : ℕ) : Prop :=
  ∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
  ∀ (fee : ℕ → ℕ) (a : ℕ), (∀ i, fee i ≤ i^a) → ∀ i < n,
    let t := tip G n (x.early + first D x.logs)
    let cut := fun j => update G mode x n D (ask w n i mode j) (oracle (ask w n i mode j))
    call Q F L G d w n i mode t (cut 0) (cut 1) = reply L G d w n D mode x oracle i ∧
    window fee Q F L G d w n i mode t (cut 0) (cut 1) ((e+2)^(7*a+7))

theorem invoice (h : Signed L d) (g : GcdOf L d G) (u : Usage L G d w n D mode x oracle)
    (le : ∀ i < n, decoder d (Resources.block w n i mode) ≤ e) :
    Invoice L G d w n D mode x oracle e := by
  intro Q F cq cf fee a charge i hi t cut
  obtain ⟨hit,_,_,_,_,_,sz,_,proof,_⟩ := u Q F cq cf i hi
  exact ⟨hit,sz,price_suite h g cf proof (le i hi) charge⟩

theorem site_invoice {j t b : ℕ} {m : ℕ → ℕ} (h : Signed L d) (g : GcdOf L d G)
    (ledger : SiteLedger D n d j t b w mode m L G x oracle e) :
    Invoice L G d w n D mode x oracle e := by
  apply invoice h g ledger.2.2.1
  intro i hi
  exact (Nat.le_add_left _ _).trans (ledger.2.2.2 i hi).1

end Requests

end
end LocalXII
