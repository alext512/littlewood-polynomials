import LocalXII.ImageReply
import LocalXII.ReadD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Reader
open SignReserve Schedule Compression Circuit
open scoped Classical
variable {P H L G T : ℤ[X]} {A B W E : ℝ[X]} {n d D i b w j r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {l : Book} {e : Entry} {x y : Data}

open Cost
variable {Q : Query} {F : DetZ} {a q t u : ℕ} {δ : ℝ} {oracle : ℕ → Vec G}

theorem valid (hd : 1 ≤ D) (dd : d ≤ D) (h : Signed L d) (c : GcdOf L d G)
    (long : 100*D^7 ≤ n) : Valid G n D := by
  have large := (long_enough hd long).1
  have r := (signed_circles h c dd (fun _ => 0)).1
  exact ⟨by omega,by omega,long,r.size.trans (by omega),reverse_closed h c⟩

def site (Q : Query) (F : DetZ) (hp : G.Monic) (m : ℕ → ℕ) (L : ℤ[X]) (d n D a q t : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) (oracle : ℕ → Vec G) :=
  let x := plan F t hp m n D mode T (oracle n)
  visit Q F hp L d (span d a q) n D mode x oracle

theorem site_eq (cq : ExactQuery Q) (f : ExactDet F) (hp : G.Monic) (v : Valid G n D)
    (pos : 0 < t) (div : ∀ i, Whole t (oracle n i)) (ps : 0 < δ) (h : Full.Form a q u δ)
    (sm : LeanBook D (Direct.planner G m n D mode T (oracle n)).logs) (L : ℤ[X]) (d : ℕ) :
    site Q F hp m L d n D a q t mode T oracle = Direct.localWord m L G d n D δ mode T oracle := by
  simp only [site,span_eq d ps h,plan_eq f hp v pos (to_word div) sm]
  exact visit_eq cq f hp v sm _ _ _ _ _

theorem partD {M : ℝ} {U : ℕ → ℤ} {W : ℕ → ℝ}
    (cq : ExactQuery Q) (f : ExactDet F)
    (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum G) D n M)
    (sl : Slack (layers D m) n U W mode δ) (pay : P₀ D*(M+logSlack δ) ≤ n*δ)
    (eq : ∀ b ≤ n, oracle b = pref G W b)
    (form : Full.Form a q u δ) (pos : 0 < t) (div : ∀ i, Whole t (oracle n i)) :
    Direct.compute Q F L d = G ∧
    Realized m G D n U W mode
      (site Q F c.monic m L d n D a q t mode (pack n U %ₘ layers D m) oracle)
      (allowanceD D M δ) := by
  obtain ⟨-,-,-,sizes,cap⟩ := Direct.logWidth_spec h.pos sl.pos sl.upper
  have long := (poly_guards hd dd sl.pos sl.upper p.one cap pay).1
  have v := valid (by omega) dd h c long
  obtain ⟨small,done⟩ := apply_choice Direct.ready h c hd dd p sl pay sizes cap eq
  rw [site_eq cq f c.monic v pos div sl.pos form small.small]
  exact ⟨Direct.compute_eq h c cq f,done⟩

end Reader

end
end LocalXII
