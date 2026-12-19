import Symmetry.Polynomial
import Symmetry.Partition

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The two readings of the original conjecture and the partition version.
The conclusion from an exact witness fails even if the reflected
polynomial is only required to have order at least k. -/

def ExactConjecture : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → (∃ P, Littlewood n P ∧ Exactly P k) →
    ∃ Q, Littlewood n Q ∧ Exactly Q k ∧ Mirror n k Q

def AtLeastConjecture : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → (∃ P, Littlewood n P ∧ AtLeast P k) →
    ∃ Q, Littlewood n Q ∧ AtLeast Q k ∧ Mirror n k Q

def PartitionConjecture : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → (∃ A, Equipowerful n k A ∧ ¬ EqualPowers n A k) →
    ∃ B, Equipowerful n k B ∧ SetMirror n k B

theorem Failure.polynomials {n k : ℕ} (f : Failure n k) :
    (∃ P, Littlewood n P ∧ Exactly P k) ∧
    (∀ P, Littlewood n P → ∀ j, AtLeast P j → j ≤ k) ∧
    ¬ ∃ P, Littlewood n P ∧ AtLeast P k ∧ Mirror n k P :=
  polynomial_failure f.length f.maximumExact.1 (fun _ x => f.maximum.2 x) f.excluded

theorem original_unbounded (b : ℕ) :
    ∃ n k : ℕ, b < n ∧ b < k ∧ k%2 = 0 ∧
    (∃ P, Littlewood n P ∧ Exactly P k) ∧
    (∀ P, Littlewood n P → ∀ j, AtLeast P j → j ≤ k) ∧
    (¬ ∃ P, Littlewood n P ∧ AtLeast P k ∧ Mirror n k P) ∧
    (∃ A, Equipowerful n k A ∧ ¬ EqualPowers n A k) ∧
    (∀ j A, Equipowerful n j A → j ≤ k) ∧
    ¬ ∃ A, Equipowerful n k A ∧ SetMirror n k A := by
  obtain ⟨n,k,gn,gk,f,_⟩ := unbounded b
  obtain ⟨p,h,no⟩ := f.polynomials
  exact ⟨n,k,gn,gk,f.even,p,h,no,partition_failure f⟩

theorem disproof :
    ¬ ExactConjecture ∧ ¬ AtLeastConjecture ∧ ¬ PartitionConjecture := by
  obtain ⟨n,k,hn,hk,_,hex,_,none,ha,_,nr⟩ := original_unbounded 0
  refine ⟨?_,?_,fun H => nr (H n k hn hk ha)⟩
  · intro H
    obtain ⟨Q,hq,e,m⟩ := H n k hn hk hex
    exact none ⟨Q,hq,e.1,m⟩
  · intro H
    obtain ⟨P,hp,e⟩ := hex
    exact none (H n k hn hk ⟨P,hp,e.1⟩)

end

end Symmetry
