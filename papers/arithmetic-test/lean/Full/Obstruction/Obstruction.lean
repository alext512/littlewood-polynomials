import Obstruction.Bound
import Obstruction.Scale

namespace Obstruction
open Finset

/-! Final statements in the moment convention, at the finite scales
where the numerical margin in (2) is at least one full block. -/

variable {n s : ℕ} {δ : ℝ}

def Attainable (n k : ℕ) := ∃ u, Signs n u ∧ Order n u k
def Precisely (n k : ℕ) := ∃ u, Signs n u ∧ Exact n u k
def Reflected (n k : ℕ) (u : Word) := ∀ j < n, u (n-1-j) = (-1:ℤ)^k * u j

theorem reflection_rule (s : ℕ) : (-1:ℤ)^(28*s+4) = 1 := by
  rw [pow_add,pow_mul,show (-1:ℤ)^28 = 1 by decide,one_pow,one_mul]
  decide

theorem no_reflection (h : Layout n s) :
    ¬ ∃ u, Signs n u ∧ Order n u (28*s+4) ∧ Reflected n (28*s+4) u := by
  rintro ⟨u,sig,o,ref⟩
  apply (at_bound h sig o).2.1
  intro i hi
  rw [ref i hi,reflection_rule,one_mul]

theorem maximum (h : Layout n s) (existsOrder : Attainable n (28*s+4)) :
    IsGreatest {k | Attainable n k} (28*s+4) ∧
    IsGreatest {k | Precisely n k} (28*s+4) ∧
    (¬ ∃ u, Signs n u ∧ Order n u (28*s+4) ∧ Reflected n (28*s+4) u) ∧
    (¬ ∃ u, Signs n u ∧ Exact n u (28*s+4) ∧ Reflected n (28*s+4) u) := by
  obtain ⟨u,sig,o⟩ := existsOrder
  refine ⟨⟨⟨u,sig,o⟩,?_⟩,⟨⟨u,sig,exact_at h sig o⟩,?_⟩,no_reflection h,?_⟩
  · rintro k ⟨v,hv,a⟩
    exact upper h hv a
  · rintro k ⟨v,hv,a⟩
    exact upper h hv a.1
  · rintro ⟨v,hv,a,b⟩
    exact no_reflection h ⟨v,hv,a.1,b⟩

theorem finite_obstruction (dyad : 28*s+4+200 ≤ 2 ^ n.factorization 2)
    (rem : n%29 = 18 ∨ n%29 = 11)
    (margin : 29 ≤ δ * (29:ℝ)^(s+1))
    (lo : (1+δ)*(29:ℝ)^(s+1) ≤ n) (hi : (n:ℝ) ≤ (2-δ)*29^(s+1)) :
    (∀ k, Attainable n k → k ≤ 28*s+4) ∧
    (∀ u, Signs n u → Order n u (28*s+4) →
       Exact n u (28*s+4) ∧ ¬Symmetric n u ∧
       ∃! S, S ∈ candidates ∧ Reads 29 n s u (vector n S)) ∧
    candidates.card = 4 ∧ (∀ S ∈ candidates, Allowed 29 n s 4 (vector n S)) ∧
    (∀ z, Allowed 29 n s 4 z → ∃! S, S ∈ candidates ∧ ∀ i < 29, z i = vector n S i) := by
  have h := scale (even_of_dyadic dyad) rem margin lo hi
  refine ⟨?_,fun _ sig a => at_bound h sig a,candidates_card,fun _ e => admissible h e,
    fun _ e => unique_vector h e⟩
  rintro k ⟨u,sig,o⟩
  exact upper h sig o

end Obstruction
