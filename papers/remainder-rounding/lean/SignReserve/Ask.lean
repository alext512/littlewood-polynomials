import SignReserve.Recover

namespace SignReserve
open Finset

/-- All feasibility inputs, in order, including failed attempts. -/
def asks {α : Type} (ok : List α → Bool) : List α → List (List α)
  | [] => []
  | i :: l => asks ok l ++ [i :: takePins ok l]

theorem asks_size {α : Type} (ok : List α → Bool) (l : List α) :
    (asks ok l).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [asks,List.length_append,ih,List.length_cons,List.length_nil]

theorem take_sub {α : Type} (ok : List α → Bool) (l : List α) :
    ∀ a ∈ takePins ok l, a ∈ l := by
  induction l with
  | nil => exact fun _ h => h
  | cons i l ih =>
    intro a ha
    rw [takePins] at ha
    split at ha
    · exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (ih a))
    · exact List.mem_cons_of_mem _ (ih _ ha)

theorem asks_sub {α : Type} (ok : List α → Bool) (l p : List α) (h : p ∈ asks ok l) :
    p.length ≤ l.length ∧ ∀ a ∈ p, a ∈ l := by
  induction l with
  | nil => simp [asks] at h
  | cons i l ih =>
    rw [asks,List.mem_append,List.mem_singleton] at h
    rcases h with m | rfl
    · obtain ⟨le,sub⟩ := ih m
      exact ⟨le.trans (Nat.le_succ _),fun a ha => List.mem_cons_of_mem _ (sub a ha)⟩
    · exact ⟨Nat.succ_le_succ (take_length ok l),fun a ha =>
        List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (take_sub ok l a))⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def queryList (Q : Query) (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (keys : List ι) :=
  asks (fun p => Q ι _ B (pinRows A p) (pinRhs y p)) (trials B keys)

/-- Literal feasibility and recovery dimensions, with the original height
unchanged even for a rejected question. -/
def Budget (Q : Query) (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (keys : List ι)
    (m k b : ℕ) :=
  Fintype.card ι ≤ m ∧ Fintype.card κ ≤ k ∧
  (queryList Q B A y keys).length ≤ 2*m ∧
    ∀ p : Pins ι, (p ∈ queryList Q B A y keys ∨ p = selectPins Q B A y keys) →
      Fintype.card (κ ⊕ Fin p.length) ≤ k+2*m ∧
      (∀ i j, |pinRows A p i j| ≤ 2^b) ∧ (∀ j, |pinRhs y p j| ≤ 2^b)

variable {m k b : ℕ} {A : ι → κ → ℤ} {y : κ → ℤ}

theorem ask_budget (Q : Query) (B : Finset ι) (keys : List ι)
    (cols : Fintype.card ι ≤ m) (rows : Fintype.card κ ≤ k)
    (num : keys.length ≤ m)
    (ha : ∀ i j, |A i j| ≤ 2^b) (hy : ∀ j, |y j| ≤ 2^b) :
    Budget Q B A y keys m k b := by
  let ok (p : Pins ι) := Q ι _ B (pinRows A p) (pinRhs y p)
  have length := (trial_size B keys).trans (Nat.mul_le_mul_left 2 num)
  refine ⟨cols,rows,?_,?_⟩
  · rw [queryList,asks_size]
    exact length
  intro p req
  have sub : p.length ≤ (trials B keys).length ∧ ∀ t ∈ p, t ∈ trials B keys := by
    rcases req with e|rfl
    · exact asks_sub ok _ _ e
    · exact ⟨take_length ok _,take_sub ok _⟩
  have one : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_le_add rows (sub.1.trans length)
  · rintro i (j|j)
    · exact ha i j
    · rw [pinRows]
      split <;> simp only [abs_zero,abs_one] <;> omega
  · rintro (j|j)
    · exact hy j
    · have ad := ((trial_mem _ _ _).mp (sub.2 _ (List.get_mem p j))).2
      rw [pinRhs]
      split at ad
      · rw [Bit.abs ad]; exact one
      · rw [ad,abs_zero]
        positivity

end SignReserve
