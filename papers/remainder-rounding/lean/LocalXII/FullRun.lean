import LocalXII.ImageBudget

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit Cost Resources
open scoped Classical
variable {n d k u v b w a c i j D : ℕ} {P T L G : ℤ[X]} {mode : Option ℤ} {m : ℕ → ℕ}

/-- The caller supplies the finite coefficients of L, its degree, the signed
mode, m through D, the length, a rational interval and one remainder.
The LP and determinant implementations are parameters. -/
def complete (Q : Query) (F : DetZ) (m : ℕ → ℕ) (L : ℤ[X]) (d n D a b : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) : ℕ → ℤ :=
  let G := Direct.compute Q F L d
  if hp : G.Monic then batch Q F hp m L d n D a b mode T else fun _ => 0

theorem complete_eq {Q : Query} {F : DetZ} {δ M : ℝ} {H : ℕ → ℤ}
    (cq : ExactQuery Q) (f : ExactDet F) (h : Signed L d) (g : GcdOf L d G) (v : Valid G n D)
    (form : Full.Form a b u δ) (ledger : Full.FullLedger D n d u a b δ M mode m L G H c) :
    let T := pack n H %ₘ layers D m
    complete Q F m L d n D a b mode T =
      Direct.localWord m L G d n D δ mode T (Full.oracle (layers D m) T G mode n a b) := by
  intro T
  dsimp only [complete]
  rw [Direct.compute_eq h g cq f,dif_pos g.monic]
  exact batch_eq cq f g.monic v form ledger

theorem full_word :
    ∃ c e : ℕ, ∀ {D n d u a b : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {A δ : ℝ} {mode : Option ℤ} {H : ℕ → ℤ} {W : ℕ → ℝ},
      Signed L d → GcdOf L d G → 2 ≤ D → d ≤ D → (layers D m).natDegree ≤ D →
      Offer m (LocalXII.spectrum G) D n A → Slack (layers D m) n H W mode δ →
      P₀ D*(A+logSlack δ) ≤ n*δ → Full.Form a b u δ → Bits u (pack n H %ₘ layers D m) →
      let T := pack n H %ₘ layers D m
      let V := Full.fill refQuery refDet (layers D m) T mode n a b
      let y := complete refQuery refDet m L d n D a b mode T
      let z := (D+⌈δ⁻¹⌉₊+Spec.digits n+Full.prefixCap D n u+2)^c
      Slack (layers D m) n H V mode δ ∧
      Realized m G D n H V mode y (allowanceD D A δ) ∧
      (∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
        complete Q F m L d n D a b mode T = y) ∧
      Full.FullLedger D n d u a b δ A mode m L G H z ∧
      linear n (D+n) (Full.lpBits D n u) + n*z ≤ (D+n+u+2)^e := by
  obtain ⟨c,e,p⟩ := Full.batch_output
  refine ⟨c,e,?_⟩
  intro D n d u a b m L G A δ mode H W h g hd dd sm o s pay form cap T V y z
  obtain ⟨ledger,total⟩ := p h g hd dd sm o s pay form cap
  have v := money h g hd dd o s.pos s.upper pay
  have e := complete_eq refQuery_exact refDet_exact h g v form ledger
  unfold y T
  rw [e]
  exact ⟨ledger.2.1,ledger.2.2.2.2.2.1,fun _ _ cq f => complete_eq cq f h g v form ledger,ledger,total⟩

end Reader

end
end LocalXII
