import SignReserve.Ask

namespace SignReserve
open Finset
noncomputable section

def gramBits (m k b : ℕ) := k + 2*m + (b+b)

def recoveryBits (m k b : ℕ) := minorBits m (gramBits m k b)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : ι → κ → ℤ} {y : κ → ℤ} {Q : Query} {B : Finset ι}
    {keys : List ι} {m k b : ℕ} {D : DetZ}

/-- Entries and absolute determinants of the Gram matrix and all
numerator matrices read by recover. -/
theorem Budget.recovery (ok : Budget Q B A y keys m k b) (cd : ExactDet D) :
    let p := selectPins Q B A y keys
    let T := pinRows A p
    let U := fun i j => innerZ (T i) (T j)
    let v := fun j => innerZ (pinRhs y p) (T j)
    ∀ Z : ι → ι → ℤ, (Z = U ∨ ∃ i, Z = Function.update U i v) →
      (∀ i j, |Z i j| ≤ 2^gramBits m k b) ∧ |D ι Z| ≤ 2^recoveryBits m k b := by
  intro p T U v Z eq
  obtain ⟨le,ha,hy⟩ := ok.2.2.2 p (.inr rfl)
  have gram : (2:ℤ)^(Fintype.card (κ ⊕ Fin p.length)+(b+b)) ≤ 2^gramBits m k b :=
    pow_le_pow_right₀ (by decide) (Nat.add_le_add_right le _)
  have bound (i j) : |U i j| ≤ 2^gramBits m k b :=
    (innerZ_bound (ha i) (ha j)).trans gram
  have cap (i j) : |Z i j| ≤ 2^gramBits m k b := by
    rcases eq with rfl | ⟨l,rfl⟩
    · exact bound i j
    by_cases h : i = l
    · rw [h,Function.update_self]
      exact (innerZ_bound hy (ha j)).trans gram
    · rw [Function.update_of_ne h]
      exact bound i j
  refine ⟨cap,?_⟩
  rw [cd]
  exact (int_minor_bound (Matrix.of Z) cap).trans
    (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul (Nat.add_le_add_right ok.1 _) ok.1))

end
end SignReserve
