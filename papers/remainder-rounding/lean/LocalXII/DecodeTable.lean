import LocalXII.DecodeCode

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
namespace Decoder
variable {u h i j : ℕ}

/-- The diagonal comparisons are harmless. The code check permits reads even
beyond the end of the claimed table. -/
def valid (u j : ℕ) :=
  (∀ a b : Fin u, line u j a = line u j b → a = b) ∧
  ∑ i : Fin u, u^i.val * line u j i = j

instance (u j : ℕ) : Decidable (valid u j) := by
  unfold valid
  infer_instance

def slot (u j : ℕ) : ℤ := if valid u j then signed u j else 0

theorem accepts (p : 0 < u) (σ : Arrangement u) : valid u (code σ) := by
  constructor
  · intro a b eq
    rw [at_code p,at_code p] at eq
    exact σ.injective (Fin.ext eq)
  · simp only [at_code p]
    rfl

theorem parse (p : 0 < u) (h : valid u j) :
    ∃ σ : Arrangement u, code σ = j := by
  let f : Fin u → Fin u := fun a => ⟨line u j a,Nat.mod_lt _ p⟩
  have inj : Function.Injective f := by
    intro a b e
    exact h.1 a b (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),h.2⟩

theorem read (p : 0 < u) (j : ℕ) : slot u j = (alternating u).coeff j := by
  unfold slot
  split
  next h =>
    obtain ⟨σ,rfl⟩ := parse p h
    exact (signed_code p σ).trans (present p σ).symm
  next h =>
    refine (absent j ?_).symm
    rintro σ rfl
    exact h (accepts p σ)

def table (u : ℕ) := ∑ j ∈ range (u^u), C (slot u j) * X^j

theorem table_eq (p : 0 < u) : table u = alternating u := by
  have eq : ∀ i ≥ u^u, (alternating u).coeff i = 0 := by
    intro i hi
    exact absent i (fun σ => ne_of_gt ((code_lt p σ).trans_le hi))
  ext j
  rw [table]
  simp only [C_mul_X_pow_eq_monomial,finset_sum_coeff,coeff_monomial,read p]
  by_cases hj : j < u^u
  · simp [hj]
  · simp [hj,eq j (by omega)]

end Decoder
end Spec

end
end LocalXII
