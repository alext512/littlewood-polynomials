import LocalXII.PlanD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve Compression
variable {n d D q w : ℕ} {m g : ℕ → ℕ} {mode : Option ℤ} {L G T : ℤ[X]}
  {A δ : ℝ} {H : ℕ → ℤ} {W : ℕ → ℝ} {x : Data} {oracle : ℕ → Vec G}

def Planner := ∀ G : ℤ[X], (ℕ → ℕ) → ℕ → ℕ → Option ℤ → ℤ[X] → Vec G → Data

def Ready (ρ : Planner) :=
  ∀ (G : ℤ[X]) m n D mode T (u : Vec G),
    (∃ x, Plan m n D mode G T u x) → Plan m n D mode G T u (ρ G m n D mode T u)

theorem planner_exists : ∃ ρ : Planner, Ready ρ := by
  classical
  have one (G : ℤ[X]) (m : ℕ → ℕ) (n D : ℕ) (mode : Option ℤ) (T : ℤ[X]) (u : Vec G) :
      ∃ x, (∃ y, Plan m n D mode G T u y) → Plan m n D mode G T u x := by
    by_cases h : ∃ y, Plan m n D mode G T u y
    · obtain ⟨y,h⟩ := h; exact ⟨y,fun _ => h⟩
    exact ⟨⟨0,[]⟩,fun e => False.elim (h e)⟩
  choose ρ good using one
  exact ⟨ρ,good⟩

def query (ρ : Planner) (m : ℕ → ℕ) (L G : ℤ[X]) (d w n D : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) (oracle : ℕ → Vec G) : ℕ → ℤ :=
  reply L G d w n D mode (ρ G m n D mode T (oracle n)) oracle

theorem same_cuts (ρ : Planner) (m : ℕ → ℕ) (L G : ℤ[X]) (d w n D : ℕ)
    (mode : Option ℤ) (T : ℤ[X]) (i : ℕ) (f g : ℕ → Vec G) (full : f n = g n)
    (a : f (ask w n i mode 0) = g (ask w n i mode 0))
    (b : f (ask w n i mode 1) = g (ask w n i mode 1)) :
    query ρ m L G d w n D mode T f i = query ρ m L G d w n D mode T g i := by
  simp only [query,reply,full,a,b]

theorem apply_choice {ρ : Planner} (ok : Ready ρ)
    (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum G) D n A) (sl : Slack (layers D m) n H W mode δ)
    (pay : P₀ D*(A+logSlack δ) ≤ n*δ)
    (s : Sizes d q w δ) (bnd : (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ)
    (eq : ∀ b ≤ n, oracle b = pref G W b) :
    Reduced n D (ρ G m n D mode (pack n H %ₘ layers D m) (oracle n)) ∧
    Realized m G D n H W mode (query ρ m L G d w n D mode (pack n H %ₘ layers D m) oracle)
      (allowanceD D A δ) := by
  obtain ⟨long,gap₀,room⟩ := poly_guards hd dd sl.pos sl.upper p.one bnd pay
  have pos := s.posWidth
  have n0 : 0 < n := by omega
  have r := ok G m n D mode _ (oracle n) (plan_exists h dd n0 sl G _)
  obtain ⟨a,b⟩ := local_explicit h c dd long gap₀ s room p sl eq r
  exact ⟨a,b.increase (poly_rows hd dd ((c.rank h).2.trans dd)
    sl.pos sl.upper p.one bnd)⟩

end Schedule

end
end LocalXII
