import LocalXII.RequestJoin

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Requests
open SignReserve Schedule Cost Resources
open scoped Matrix
variable {n d s q w b a i D k u v : ℕ} {e : Entry} {l : Book} {F : DetZ}
  {τ : ℕ → ℕ} {mode : Option ℤ} {L G : ℤ[X]} {x : Data}

open Spec
theorem site_cost {c : ℕ} (a : ℕ) :
    ∃ p : ℕ, ∀ {D n d u w j t N : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]} {mode : Option ℤ}
      {x : Data} {oracle : ℕ → Vec G},
      D ≤ N → Signed L d → GcdOf L d G →
      SiteLedger D n d j t u w mode m L G x oracle ((N+2)^c) →
      Exchanges a (fun τ F => extension τ F D x.logs) L G d w n D mode x oracle
        ((N+2)^p) := by
  obtain ⟨r,h⟩ := one_budget a
  refine ⟨tariffDegree a r c,?_⟩
  intro D n d u w j t N m L G mode x oracle hd hl hg ledger
  apply combined _ _ (site_invoice hl hg ledger)
  intro F cf τ b
  exact (h cf b ledger.1.1.small).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right hd 2) _)

theorem part_d_total (a : ℕ) :
    ∃ c p : ℕ, ∀ {D n d u v q : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {M δ : ℝ} {mode : Option ℤ} {U : ℕ → ℤ} {W : ℕ → ℝ} {r : Reader.Source G},
      Signed L d → ∀ g : GcdOf L d G, 2 ≤ D → d ≤ D →
      Offer m (LocalXII.spectrum G) D n M → Slack (layers D m) n U W mode δ →
      P₀ D*(M+logSlack δ) ≤ n*δ → Full.Form v q u δ →
      (∀ j ≤ n, Reader.real r j = pref G W j) →
      Bits u (pack n U %ₘ layers D m) → SignReserve.Short u (Reader.real r n) →
      let T := pack n U %ₘ layers D m
      let x := Direct.planner G m n D mode T (Reader.real r n)
      let y := Reader.run refQuery refDet g.monic m L d n D v q mode T r
      let z := D + Reader.inverse v q + digits n + u + 2
      Realized m G D n U W mode y (allowanceD D M δ) ∧
      SiteLedger D n d (planBits u D n) (u+shiftBits D n) u (Reader.span d v q)
        mode m L G x (Reader.real r) (z^c) ∧
      Exchanges a (fun τ F => extension τ F D x.logs) L G d (Reader.span d v q)
        n D mode x (Reader.real r) (z^p) := by
  obtain ⟨c,h⟩ := Reader.rational_site
  obtain ⟨p,hp⟩ := site_cost (c:=c) a
  refine ⟨c,p,?_⟩
  intro D n d u v q m L G M δ mode U W r hl hg hd dd off sl pay form pr bits small
  obtain ⟨done,_,_,_,ledger⟩ := h hl hg hd dd off sl pay form pr bits small
  exact ⟨done,ledger,hp (by omega) hl hg ledger⟩

end Requests

end
end LocalXII
