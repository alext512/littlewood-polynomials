import LocalXII.LoopD
import LocalXII.Driver
import LocalXII.BillD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

def localWord (m : ℕ → ℕ) (L G : ℤ[X]) (d n D : ℕ) (δ : ℝ)
    (mode : Option ℤ) (T : ℤ[X]) (oracle : ℕ → Vec G) :=
  query planner m L G d (width d δ) n D mode T oracle

theorem single_site (m : ℕ → ℕ) (L G : ℤ[X]) (d n D : ℕ) (δ : ℝ)
    (mode : Option ℤ) (T : ℤ[X]) (i : ℕ) (f g : ℕ → Vec G) (full : f n = g n)
    (a : f (ask (width d δ) n i mode 0) = g (ask (width d δ) n i mode 0))
    (b : f (ask (width d δ) n i mode 1) = g (ask (width d δ) n i mode 1)) :
    localWord m L G d n D δ mode T f i = localWord m L G d n D δ mode T g i :=
  same_cuts planner m L G d _ n D mode T i _ _ full a b

open Cost
theorem output {M δ : ℝ} {a : ℕ} {u : ℕ → ℤ} {W : ℕ → ℝ} {oracle : ℕ → Vec G}
    (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum G) D n M)
    (sl : Slack (layers D m) n u W mode δ) (pay : P₀ D*(M+logSlack δ) ≤ n*δ)
    (eq : ∀ b ≤ n, oracle b = pref G W b)
    (z : Bits a (pack n u %ₘ layers D m)) (prefSize : SignReserve.Short a (oracle n)) :
    let T := pack n u %ₘ layers D m
    let x := planner G m n D mode T (oracle n)
    let w := width d δ
    Realized m G D n u W mode (localWord m L G d n D δ mode T oracle) (allowanceD D M δ) ∧
    Reduced n D x ∧ (∃ den, StoredQ D n mode x (planBits a D n) (a+shiftBits D n) den) ∧
    Backend.Usage L G d w n D mode x oracle ∧
    ∀ i r, (∀ j ≤ 1, SignReserve.Short r (oracle (ask w n i mode j))) →
      Port (endBits D n (planBits a D n) (a+shiftBits D n) r)
        (toR (terminal G mode n D w i x oracle)) := by
  obtain ⟨-,-,-,sizes,cap⟩ := logWidth_spec h.pos sl.pos sl.upper
  exact query_budget ready h c hd dd p sl pay sizes cap eq z prefSize

theorem actual {M δ : ℝ} {u : ℕ → ℤ} {W : ℕ → ℝ}
    (h : Signed L d) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (LocalXII.spectrum (greatest L d)) D n M)
    (sl : Slack (layers D m) n u W mode δ) (pay : P₀ D*(M+logSlack δ) ≤ n*δ) :
    let G := greatest L d
    ∀ oracle : ℕ → Vec G, (∀ b ≤ n, oracle b = pref G W b) →
      Realized m G D n u W mode
        (localWord m L G d n D δ mode (pack n u %ₘ layers D m) oracle) (allowanceD D M δ) := by
  intro G oracle eq
  obtain ⟨-,-,-,sizes,cap⟩ := logWidth_spec h.pos sl.pos sl.upper
  exact (apply_choice ready h (greatest_spec h) hd dd p sl pay sizes cap eq).2

end Direct

end
end LocalXII
