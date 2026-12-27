import LocalXII.Pay
import LocalXII.StagesD
import LocalXII.ApplyD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

open Input
def early (P T : ℤ[X]) (n : ℕ) (mode : Option ℤ) :=
  2 * complete mode (odd_bits P T n mode) (pay P T n mode)

def issue (P G : ℤ[X]) (mode : Option ℤ) (m g : ℕ → ℕ) (n D : ℕ) (T : ℤ[X]) (E : ℝ[X]) : Data :=
  let Z := early P T n mode
  ⟨Z,expand G (baseAt n mode G Z) E D n mode m (layers D g).natDegree g⟩

theorem issue_spec (hp : P.Monic) (ok : ∃ x, Issued P G mode m g n D T E x) :
    Issued P G mode m g n D T E (issue P G mode m g n D T E) := by
  obtain ⟨x,h⟩ := ok
  cases h with
  | issue check _ =>
    exact Issued.issue (pay_exact hp check) (expand_valid _ _ _ _ le_rfl)

def planner : Planner := fun G m n D mode T u =>
  issue (joint m G D) G mode m (LocalXII.spectrum G) n D (T %ₘ joint m G D) (toWord G u)

theorem ready : Ready planner :=
  fun _ _ _ _ _ _ _ h => issue_spec (layers_monic _ _) h

end Direct

end
end LocalXII
