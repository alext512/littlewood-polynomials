import LocalXII.ImageFill

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost Resources
variable {Q : Query} {F : DetZ} {a q u c : ℕ} {δ : ℝ} {M : ℝ}

theorem money (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum G) D n M)
    (ps : 0 < δ) (le : δ ≤ 1) (pay : P₀ D*(M+logSlack δ) ≤ n*δ) :
    Valid G n D := by
  obtain ⟨-,-,-,-,cap⟩ := Direct.logWidth_spec h.pos ps le
  exact valid (by omega) dd h c (poly_guards hd dd ps le p.one cap pay).1

theorem three (Q : Query) (F : DetZ) (h : G.Monic) (m : ℕ → ℕ) (L : ℤ[X]) (d n D a q : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) (i : ℕ) (r₁ r₂ : Source G)
    (full : r₁ n = r₂ n)
    (left : r₁ (ask (span d a q) n i mode 0) = r₂ (ask (span d a q) n i mode 0))
    (right : r₁ (ask (span d a q) n i mode 1) = r₂ (ask (span d a q) n i mode 1)) :
    run Q F h m L d n D a q mode T r₁ i = run Q F h m L d n D a q mode T r₂ i := by
  have cv {b : ℕ} (e : r₁ b = r₂ b) : real r₁ b = real r₂ b := by
    funext j
    rw [real,real,e]
  simp only [run,site,visit,denominator,full,cv full,cv left,cv right]

theorem rational_site :
    ∃ c : ℕ, ∀ {D n d u a q : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {M δ : ℝ} {mode : Option ℤ} {U : ℕ → ℤ} {W : ℕ → ℝ} {r : Source G},
      Signed L d → ∀ g : GcdOf L d G, 2 ≤ D → d ≤ D →
      Offer m (LocalXII.spectrum G) D n M → Slack (layers D m) n U W mode δ →
      P₀ D*(M+logSlack δ) ≤ n*δ → Full.Form a q u δ →
      (∀ b ≤ n, real r b = pref G W b) →
      Bits u (pack n U %ₘ layers D m) → SignReserve.Short u (real r n) →
      let T := pack n U %ₘ layers D m
      let x := Direct.planner G m n D mode T (real r n)
      let y := run refQuery refDet g.monic m L d n D a q mode T r
      Realized m G D n U W mode y (allowanceD D M δ) ∧
      0 < denominator r n ∧ denominator r n ≤ 2^u ∧
      (∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
        Direct.compute Q F L d = G ∧ run Q F g.monic m L d n D a q mode T r = y) ∧
      SiteLedger D n d (planBits u D n) (u+shiftBits D n) u (span d a q)
        mode m L G x (real r) ((D + inverse a q + Spec.digits n + u + 2)^c) := by
  obtain ⟨limit,bound⟩ := one_bound
  refine ⟨limit,?_⟩
  intro D n d u a q m L G M δ mode U W r h g hd dd p sl pay form eq z bnd T x y
  obtain ⟨done,book⟩ := bound h g hd dd p sl pay eq z bnd
  have v := money h g hd dd p sl.pos sl.upper pay
  have ref : y = Direct.localWord m L G d n D δ mode T (real r) :=
    run_eq refQuery_exact refDet_exact g.monic v sl.pos form book.1.1.small _ _
  rw [ref,span_eq d sl.pos form,inverse_eq sl.pos form]
  exact ⟨done,den_pos _ _,den_size bnd,fun _ _ cq f =>
    ⟨Direct.compute_eq h g cq f,run_eq cq f g.monic v sl.pos form book.1.1.small _ _⟩,book⟩

end Reader

end
end LocalXII
