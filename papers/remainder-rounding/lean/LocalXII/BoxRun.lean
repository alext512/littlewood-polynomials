import LocalXII.BoxPrefix
import LocalXII.ReadD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Full
open SignReserve Schedule Compression Cost
open scoped Classical
variable {n d D k i a b u v j r : ℕ} {m : ℕ → ℕ} {P G T L : ℤ[X]} {H : ℕ → ℤ}
  {W : ℕ → ℝ} {mode : Option ℤ} {δ : ℝ} {x : Fin n → ℝ} {σ : ℤ}

open Resources Direct

def FullLedger (D n d u a b : ℕ) (δ A : ℝ) (mode : Option ℤ)
    (m : ℕ → ℕ) (L G : ℤ[X]) (H : ℕ → ℤ) (bound : ℕ) :=
  let P := layers D m
  let T := pack n H %ₘ P
  let V := fill refQuery refDet P T mode n a b
  let O := oracle P T G mode n a b
  let e := prefixCap D n u
  Budget refQuery univ (matrix P mode a) (rhs n P T b) (List.finRange n) n (D+n) (lpBits D n u) ∧
  Slack P n H V mode δ ∧ SignReserve.Short (vectorBits D n u) V ∧
  (∀ i ≤ n, O i = pref G V i) ∧
  (∀ i, SignReserve.Short e (O i)) ∧
  Realized m G D n H V mode (localWord m L G d n D δ mode T O) (allowanceD D A δ) ∧
  SiteLedger D n d (planBits e D n) (e + shiftBits D n) e (Direct.width d δ)
    mode m L G (planner G m n D mode T (O n)) O bound

theorem full_output :
    ∃ c : ℕ, ∀ {D n d u a b : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {A δ : ℝ} {mode : Option ℤ} {H : ℕ → ℤ} {W : ℕ → ℝ},
      Signed L d → GcdOf L d G → 2 ≤ D → d ≤ D → (layers D m).natDegree ≤ D →
      Offer m (LocalXII.spectrum G) D n A → Slack (layers D m) n H W mode δ →
      P₀ D*(A+logSlack δ) ≤ n*δ → Form a b u δ → Bits u (pack n H %ₘ layers D m) →
      FullLedger D n d u a b δ A mode m L G H
        ((D+⌈δ⁻¹⌉₊+Spec.digits n+prefixCap D n u+2)^c) := by
  obtain ⟨c,bound⟩ := one_bound
  refine ⟨c,?_⟩
  intro D n d u a b m L G A δ mode H W h g hd dd sz p s pay form cap
  obtain ⟨bill,good,sm,eq,hi⟩ :=
    obtained (products m sz) (signed_circles h g dd m).1 form s cap
  exact ⟨bill,good,sm,eq,hi,bound h g hd dd p good pay eq (cap.mono input_le) (hi n)⟩

end Full

end
end LocalXII
