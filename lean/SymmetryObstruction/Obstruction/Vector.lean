import Obstruction.Pairs
import Obstruction.Enumeration

namespace Obstruction
open Finset

/-! Exact connection to the signed binomial sums D_t. -/

namespace Search

def positive (u : Word) : Choice := (range 18).filter (fun j => u j = 1)
def word (S : Choice) (j : ℕ) : ℤ := if j ∈ S then 1 else -1
def value (S : Choice) (t : ℕ) : ℕ := ∑ j ∈ S, j.choose t
def score (S : Choice) (t : ℕ) : ℤ := 2 * (value S t : ℤ) - (18:ℕ).choose (t+1)
def pass (S : Choice) (t : ℕ) : Prop := 2 * value S t % 29 = (18:ℕ).choose (t+1) % 29
instance (S : Choice) (t : ℕ) : Decidable (pass S t) := by unfold pass; infer_instance

variable {S : Choice} {u : Word} {t : ℕ}

theorem signs_word (S : Choice) : Signs 18 (word S) := by
  intro j _
  unfold word
  split <;> simp

theorem word_positive (sig : Signs 18 u) {j : ℕ} (hj : j < 18) :
    word (positive u) j = u j := by
  rcases sig j hj with h|h <;> simp [word,positive,h,hj]

theorem positive_word (h : S ⊆ range 18) : positive (word S) = S := by
  ext j
  rw [positive, mem_filter, word]
  by_cases a : j ∈ S
  · simp [a,h a]
  · simp [a]

theorem hockey (n t : ℕ) : ∑ j ∈ range n, j.choose t = n.choose (t+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem word_score (h : S ⊆ range 18) (t : ℕ) : column 18 (word S) t = score S t := by
  have a : ∑ j ∈ range 18, (if j ∈ S then j.choose t else 0) = value S t := by
    rw [← sum_filter, show (range 18).filter (fun j => j ∈ S) = S by
      ext i
      rw [mem_filter]
      exact ⟨fun h => h.2,fun e => ⟨h e,e⟩⟩]
    rfl
  rw [column,score,← a,← hockey]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold word
  split <;> ring

theorem score_eq (sig : Signs 18 u) (t : ℕ) : column 18 u t = score (positive u) t := by
  have sub : positive u ⊆ range 18 := filter_subset _ _
  rw [← word_score sub, column, column]
  apply sum_congr rfl
  intro j hj
  rw [word_positive sig (mem_range.mp hj)]

theorem pass_iff (S : Choice) (t : ℕ) : pass S t ↔ (29:ℤ) ∣ score S t := by
  rw [pass,score]
  omega

theorem first_score (S : Choice) : score S 0 = 2 * (S.card:ℤ) - 18 := by
  simp [score,value]

theorem balanced (sig : Signs 18 u) :
    ∑ i ∈ range 18, u i = 0 ↔ (positive u).card = 9 := by
  have eq := score_eq sig 0
  rw [first_score] at eq
  simp only [column,Nat.choose_zero_right,Nat.cast_one,mul_one] at eq
  omega

def survivors : ℕ → Finset Choice
  | 0 => (range 18).powersetCard 9
  | t+1 => (survivors t).filter (fun S => pass S (t+1))

theorem survives : S ∈ survivors t ↔
    S ⊆ range 18 ∧ S.card = 9 ∧ ∀ j ≤ t, pass S j := by
  induction t with
  | zero =>
    rw [survivors, mem_powersetCard]
    refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, pass_iff, first_score,h.2]
    decide
  | succ t ih =>
    rw [survivors,mem_filter,ih]
    constructor
    · rintro ⟨⟨a,b,c⟩,d⟩
      refine ⟨a,b,?_⟩
      intro j hj
      rcases eq_or_lt_of_le hj with e|l
      · exact e.symm ▸ d
      · exact c _ (Nat.le_of_lt_succ l)
    · exact fun h => ⟨⟨h.1,h.2.1,fun j hj => h.2.2 j (by omega)⟩,h.2.2 _ le_rfl⟩

theorem pattern_iff (sig : Signs 18 u) :
    Pattern u (t+1) ↔ positive u ∈ survivors t := by
  rw [survives]
  constructor
  · intro a
    refine ⟨filter_subset _ _,(balanced sig).mp a.balance,?_⟩
    intro j hj
    rw [pass_iff,← score_eq sig]
    exact a.vanish j (by omega)
  · rintro ⟨_,a,b⟩
    refine ⟨sig,(balanced sig).mpr a,?_⟩
    intro j hj
    rw [score_eq sig, ← pass_iff]
    exact b _ (by omega)

end Search

end Obstruction
