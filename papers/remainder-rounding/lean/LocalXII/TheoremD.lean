import LocalXII.Finite
import LocalXII.Absolute
import LocalXII.Width
import Mathlib.NumberTheory.Bertrand

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

open SignReserve

variable {L G : ℤ[X]} {n d D : ℕ} {m : ℕ → ℕ} {A δ : ℝ} {mode : Option ℤ}
    {H : ℕ → ℤ} {W : ℕ → ℝ}

def allowanceD (D : ℕ) (A δ : ℝ) := P₀ D * (A+logSlack δ/δ)

theorem sizes_exist (pos : 0 < d) (u : 0 < δ) (le : δ ≤ 1) :
    ∃ q w, Sizes d q w δ ∧ (w:ℝ) ≤ 4*(supportBase d:ℝ)^80*logSlack δ/δ := by
  obtain ⟨q,prime,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul d pos.ne'
  obtain ⟨j,_,_,s,bnd⟩ := first_width (d:=d) (q:=q) (δ:=δ) ⟨pos,prime,lo,hi,u,le⟩
  exact ⟨q,2^j,s,bnd⟩

/-- Theorem 4, including the restricted price of (1). The small-data
assumptions on the input degree are unnecessary for this existence part. -/
theorem theorem_four (h : Signed L d) (c : GcdOf L d G) (hd : 2 ≤ D) (dd : d ≤ D)
    (p : Offer m (spectrum G) D n A) (slack : Slack (layers D m) n H W mode δ)
    (pay : P₀ D * (A + logSlack δ) ≤ n*δ) :
    ∃ f, Realized m G D n H W mode f (allowanceD D A δ) := by
  obtain ⟨q,w,ok,bnd⟩ := sizes_exist h.pos slack.pos slack.upper
  obtain ⟨long,gap,room⟩ := poly_guards hd dd slack.pos slack.upper p.one bnd pay
  obtain ⟨f,z⟩ := round_explicit h c dd long gap ok room p slack
  exact ⟨f,z.increase (poly_rows hd dd ((c.rank h).2.trans dd)
    slack.pos slack.upper p.one bnd)⟩

/-- Full price, no supplied G, and I given by its monic universal property. -/
theorem theorem_four_full (h : Signed L d) (hd : 2 ≤ D) (dd : d ≤ D)
    (indices : Supported m D) (slack : Slack (base m) n H W mode δ)
    (pay : P₀ D * (amplitude m n D + logSlack δ) ≤ n*δ) :
    ∃ (G I : ℤ[X]) (f : ℕ → ℤ), GcdOf L d G ∧ Common (base m) G I ∧
      (∀ i < n, Bit (f i)) ∧ WordSpec n f mode ∧ I ∣ pack n f - pack n H ∧
      (Decreasing m → base m ∣ L → I = base m) ∧
      (∀ k, (X-1)^k ∣ base m → (X-1)^k ∣ G →
        ∀ i < k, (taylor (1:ℤ) (pack n f)).coeff i = (taylor (1:ℤ) (pack n H)).coeff i) ∧
      ((X-1)^(m 1) ∣ pack n H → (X-1)^(m 1+1) ∣ G →
        RightSign mode (m 1) → Exactly (m 1) (pack n f)) ∧
      Discrepancy G n W f (P₀ D * (amplitude m n D+Real.log (2/δ)/δ)) := by
  obtain ⟨G,c,_⟩ := h.gcd
  rw [indices.finite_product] at slack ⊢
  obtain ⟨f,z⟩ := theorem_four h c hd dd (offer_all m _ _ _) slack pay
  exact ⟨G,_,f,c,z.common,z.bits,z.reflection,z.keep,
    fun k e => z.common.of_input (decreasing_retained k e c) (layers_monic _ _),
    fun _ => z.jets,z.exactOrder,z.rows⟩

end
end LocalXII
