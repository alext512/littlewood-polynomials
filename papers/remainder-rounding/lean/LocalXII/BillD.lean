import LocalXII.EndpointQ

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Cost
open SignReserve Schedule Compression
open scoped Classical
variable {n d s j D u v q b : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ}
  {L P G T : ℤ[X]} {A B W : ℝ[X]} {x y : ℝ}
variable {cst w i k j : ℕ} {a : Data} {oracle : ℕ → Vec G}
  {H : ℕ → ℤ} {W₀ : ℕ → ℝ} {M δ : ℝ}
def endBits (D n u v r : ℕ) :=
  localBits D n (max (u+3+mapBits D n) (max r (u+mapBits D n)+1+(r+v)))

theorem response (p : Signed L d) (c : GcdOf L d G) (dd : d ≤ D)
    (red : Reduced n D a) (long : 100*D^7 ≤ n) (h : StoredQ D n mode a u v q)
    (val : ∀ σ, mode = some σ → Bit σ) {r : ℕ}
    (oq : ∀ j ≤ 1, SignReserve.Short r (oracle (ask w n i mode j))) :
    Port (endBits D n u v r) (toR (terminal G mode n D w i a oracle)) := by
  have fit (j) : ask w n i mode j ≤ n := (cut_le _ _ _).trans (Input.extent_le _ _)
  exact endpoints p c dd red long h val (fun j hj => update_cost p c dd red long (fit j) h (oq j hj))

theorem query_budget {ρ : Planner} (ok : Ready ρ)
    (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum G) D n M)
    (sl : Slack (layers D m) n H W₀ mode δ) (pay : P₀ D*(M+logSlack δ) ≤ n*δ)
    (s : Sizes d q w δ) (bnd : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ)
    (eq : ∀ b ≤ n, oracle b = pref G W₀ b)
    (z : Bits b (pack n H %ₘ layers D m)) (prefSize : SignReserve.Short b (oracle n)) :
    let T := pack n H %ₘ layers D m
    let x := ρ G m n D mode T (oracle n)
    let u := planBits b D n
    let v := b+shiftBits D n
    Realized m G D n H W₀ mode (query ρ m L G d w n D mode T oracle) (allowanceD D M δ) ∧
    Reduced n D x ∧ (∃ den, StoredQ D n mode x u v den) ∧
    Backend.Usage L G d w n D mode x oracle ∧
    ∀ i r, (∀ j ≤ 1, SignReserve.Short r (oracle (ask w n i mode j))) →
      Port (endBits D n u v r) (toR (terminal G mode n D w i x oracle)) := by
  obtain ⟨len,margin,room⟩ := poly_guards hd dd sl.pos sl.upper p.one bnd pay
  obtain ⟨small,done⟩ := apply_choice ok h c hd dd p sl pay s bnd eq
  have nn : 0 < n := by have := s.posWidth; omega
  have req := ok G m n D mode _ (oracle n) (plan_exists h dd nn sl G _)
  have val := (sl.frame nn).unit
  obtain ⟨den,rate⟩ := plan_encoded h c dd val len (natDegree_modByMonic_le_left.trans
    (pack_width nn H).le) z prefSize small req
  exact ⟨done,small,⟨den,rate⟩,Backend.used h c dd len margin s room p sl eq req,
    fun _ _ hq => response h c dd small len rate val hq⟩

end Cost

end
end LocalXII
