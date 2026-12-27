import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Basic

namespace SignReserve

variable {ι : Type}

/-- Use the first successful test in an ordered list. -/
def scan (p : ι → Prop) [DecidablePred p] : List ι → Option ι
  | [] => none
  | i :: rest => if p i then some i else scan p rest

theorem scan_some {p : ι → Prop} [DecidablePred p] {l : List ι} {i : ι}
    (eq : scan p l = some i) : i ∈ l ∧ p i := by
  induction l with
  | nil => simp [scan] at eq
  | cons a l ih =>
    rw [scan] at eq
    split at eq
    next yes =>
      cases eq
      exact ⟨List.mem_cons_self,yes⟩
    next =>
      obtain ⟨hl,hi⟩ := ih eq
      exact ⟨List.mem_cons_of_mem _ hl,hi⟩

theorem scan_none {p : ι → Prop} [DecidablePred p] {l : List ι}
    (eq : scan p l = none) : ∀ i ∈ l, ¬p i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [scan] at eq
    split at eq
    next => contradiction
    next no =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl|e
      · exact no
      · exact ih eq i e

variable {r n : ℕ}

def swaps (r n : ℕ) := List.finRange r ×ˢ List.finRange n

theorem swap_size (r n : ℕ) : (swaps r n).length = r*n := by simp [swaps,List.length_product]

theorem in_swaps (i : Fin r) (j : Fin n) : (i,j) ∈ swaps r n := by simp [swaps]

def exchange (A : Fin r → Fin n) (p : Fin r × Fin n) := Function.update A p.1 p.2

def improves (score : (Fin r → Fin n) → ℤ) (A : Fin r → Fin n) :=
  scan (fun p => 2 * score A < score (exchange A p)) (swaps r n)

/-- An executable loop given an integer determinant-score implementation. -/
def swapLoop (score : (Fin r → Fin n) → ℤ) :
    ℕ → (Fin r → Fin n) → (Fin r → Fin n)
  | 0, A => A
  | m+1, A =>
    match improves score A with
    | none => A
    | some p => swapLoop score m (exchange A p)

end SignReserve
