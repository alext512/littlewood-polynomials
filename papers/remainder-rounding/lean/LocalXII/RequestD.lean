import LocalXII.RequestSite
import LocalXII.FullRun

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

namespace Requests
open Resources
variable {d n m k e a q b s h z i j r w D : ℕ} {L G : ℤ[X]} {Q : Query} {F : DetZ} {mode : Option ℤ}
open Backend Schedule
variable {fee : ℕ → ℕ} {x : Data} {oracle : ℕ → Vec G} {r : Vec G}
open Arithmetic Cost
variable {H : ℕ → ℤ} {W : ℕ → ℝ} {M δ : ℝ} {u : ℕ} {m : ℕ → ℕ}

def fullProgram (fee : ℕ → ℕ) (Q : Query) (F : DetZ) (P T : ℤ[X]) (mode : Option ℤ)
    (n a b : ℕ) :=
  solver fee Q F univ (Full.matrix P mode a) (Full.rhs n P T b) (List.finRange n)

theorem full_solve (ledger : Full.FullLedger D n d u a b δ M mode m L G H e)
    (cq : ExactQuery Q) (cd : ExactDet F) (charge : ∀ i, fee i ≤ i^j) :
    fullProgram fee Q F (layers D m) (pack n H %ₘ layers D m) mode n a b ≤
      (linear n (D+n) (Full.lpBits D n u)+2)^(7*j+3) := by
  rw [unique_query.unique cq refQuery_exact]
  exact price_solve ledger.1 le_rfl cd charge

theorem batch_invoice (h : Signed L d) (g : GcdOf L d G)
    (ledger : Full.FullLedger D n d u a b δ M mode m L G H e) :
    let T := pack n H %ₘ layers D m
    let O := Full.oracle (layers D m) T G mode n a b
    Invoice L G d (Direct.width d δ) n D mode (Direct.planner G m n D mode T (O n)) O e :=
  site_invoice h g ledger.2.2.2.2.2.2

theorem part_d :
    ∃ c : ℕ, ∀ {D n d u a q : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {M δ : ℝ} {mode : Option ℤ} {U : ℕ → ℤ} {W : ℕ → ℝ} {r : Reader.Source G},
      Signed L d → ∀ g : GcdOf L d G, 2 ≤ D → d ≤ D →
      Offer m (LocalXII.spectrum G) D n M → Slack (layers D m) n U W mode δ →
      P₀ D*(M+logSlack δ) ≤ n*δ → Full.Form a q u δ →
      (∀ b ≤ n, Reader.real r b = pref G W b) →
      Bits u (pack n U %ₘ layers D m) → SignReserve.Short u (Reader.real r n) →
      let T := pack n U %ₘ layers D m
      let x := Direct.planner G m n D mode T (Reader.real r n)
      let y := Reader.run refQuery refDet g.monic m L d n D a q mode T r
      Realized m G D n U W mode y (allowanceD D M δ) ∧
      Invoice L G d (Reader.span d a q) n D mode x (Reader.real r)
        ((D + Reader.inverse a q + Spec.digits n + u + 2)^c) := by
  obtain ⟨c,p⟩ := Reader.rational_site
  refine ⟨c,?_⟩
  intro D n d u a q m L G M δ mode U W r h g hd dd o sl pay form cap bits small
  obtain ⟨done,_,_,_,ledger⟩ := p h g hd dd o sl pay form cap bits small
  exact ⟨done,site_invoice h g ledger⟩

end Requests

end
end LocalXII
