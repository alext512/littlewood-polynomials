import LocalXII.ReadAccount

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Backend Circuit
variable {n d k D w r s b t u v a q i : ℕ} {e : Entry} {l : Book} {x y : Data} {mode : Option ℤ}
    {L G T P : ℤ[X]} {A δ : ℝ} {oracle : ℕ → Vec G} {m : ℕ → ℕ} {U : ℕ → ℤ} {W : ℕ → ℝ}
def SiteLedger (D n d u v a w : ℕ) (mode : Option ℤ) (m : ℕ → ℕ)
    (L G : ℤ[X]) (x : Data) (oracle : ℕ → Vec G) (c : ℕ) :=
  Measured D n u v mode x ∧
  work D n (joint m G D).natDegree 2 x.logs ≤ page D n 2 ∧
  Usage L G d w n D mode x oracle ∧
  ∀ i < n,
    perSite D n d a (block w n i mode) ≤ c ∧
    ((∀ j ≤ 1, SignReserve.Short a (oracle (ask w n i mode j))) →
      Port (endBits D n u v a) (toR (terminal G mode n D w i x oracle)))

/-- The extra numeric conclusion concerns the listed components only.
    Uniformity includes the supplied data cap and inverse slack. -/
theorem one_bound :
    ∃ c : ℕ, ∀ {D n d a : ℕ} {m : ℕ → ℕ} {L G : ℤ[X]}
      {A δ : ℝ} {mode : Option ℤ} {U : ℕ → ℤ} {W : ℕ → ℝ} {oracle : ℕ → Vec G},
      Signed L d → GcdOf L d G → 2 ≤ D → d ≤ D →
      Offer m (LocalXII.spectrum G) D n A → Slack (layers D m) n U W mode δ →
      P₀ D*(A+logSlack δ) ≤ n*δ →
      (∀ b ≤ n, oracle b = pref G W b) →
      Bits a (pack n U %ₘ layers D m) → SignReserve.Short a (oracle n) →
      let T := pack n U %ₘ layers D m
      let x := planner G m n D mode T (oracle n)
      Realized m G D n U W mode (localWord m L G d n D δ mode T oracle) (allowanceD D A δ) ∧
      SiteLedger D n d (planBits a D n) (a+shiftBits D n) a (Direct.width d δ)
        mode m L G x oracle ((D + ⌈δ⁻¹⌉₊ + digits n + a + 2)^c) := by
  obtain ⟨c,bound⟩ := single_uniform
  refine ⟨c,?_⟩
  intro D n d a m L G A δ mode U W oracle h g hd dd p sl pay eq z prefSize
  obtain ⟨-,-,-,-,cap⟩ := logWidth_spec h.pos sl.pos sl.upper
  have long := (poly_guards hd dd sl.pos sl.upper p.one cap pay).1
  obtain ⟨done,low,⟨q,hq⟩,calls,out⟩ := Direct.output h g hd dd p sl pay eq z prefSize
  have small := measured low hq long
  have width := (signed_circles h g dd m).2.size
  exact ⟨done,small,small.work width _,calls,fun i hi =>
    ⟨bound D n d a _ _ h.pos dd sl.pos sl.upper (block_le calls hi),out i a⟩⟩

end Resources

end
end LocalXII
