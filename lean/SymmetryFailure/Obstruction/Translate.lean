import Obstruction.Patterns

namespace Obstruction
open Finset

/-! Exact residue-vector statement on both translated blocks. -/

open Search

variable {n s : ℕ} {S : Choice} {z : Word}

def candidates : Finset Choice := {A.toFinset,B.toFinset,Ac.toFinset,Bc.toFinset}

def vector (n : ℕ) (S : Choice) := fill n (word S)

theorem candidates_card : candidates.card = 4 := by
  rw [candidates, ← four_sets]
  exact counts.2.2.2.1

theorem member_iff (S : Choice) : S ∈ candidates ↔ S ∈ survivors 3 := by
  rw [four_sets]
  rfl

theorem admissible (h : Layout n s) (a : S ∈ candidates) : Allowed 29 n s 4 (vector n S) := by
  apply realize_vector h
  apply (pattern_iff (signs_word S)).mpr
  have b := (member_iff S).mp a
  rw [positive_word (survives.mp b).1]
  exact b

theorem recover (n : ℕ) (a : S ∈ candidates) :
    positive (readBlock n (vector n S)) = S := by
  have sub := (survives.mp ((member_iff S).mp a)).1
  ext i
  rw [positive, mem_filter]
  constructor
  · rintro ⟨hi,e⟩
    rw [vector,fill_read n _ (mem_range.mp hi),word] at e
    by_contra no
    simp [no] at e
  · intro hi
    refine ⟨sub hi,?_⟩
    rw [vector,fill_read n _ (mem_range.mp (sub hi)),word,if_pos hi]

theorem reconstruct (h : Layout n s) (a : Allowed 29 n s 4 z) :
    ∃ S ∈ candidates, ∀ i < 29, z i = vector n S i := by
  have b := projection h a
  let T := positive (readBlock n z)
  have ht := (member_iff T).mpr ((pattern_iff b.signs).mp b)
  refine ⟨T,ht,?_⟩
  intro i hi
  rw [vector,fill]
  split
  · rename_i inside
    have d : i-offset n < 18 := by unfold Inside at inside; omega
    rw [word_positive b.signs d, readBlock, Nat.add_sub_of_le inside.1]
  · exact support a h i hi (by assumption)

theorem unique_vector (h : Layout n s) (a : Allowed 29 n s 4 z) :
    ∃! S, S ∈ candidates ∧ ∀ i < 29, z i = vector n S i := by
  obtain ⟨S,hs,e⟩ := reconstruct h a
  refine ⟨S,⟨hs,e⟩,?_⟩
  rintro T ⟨ht,d⟩
  have eq : positive (readBlock n (vector n T)) = positive (readBlock n (vector n S)) := by
    apply filter_congr
    intro i hi
    have l := slot n (mem_range.mp hi)
    rw [readBlock,readBlock,← d _ l,← e _ l]
  exact (recover n ht).symm.trans (eq.trans (recover n hs))

theorem displayed (h : Layout n s) :
    Allowed 29 n s 4 (vector n A.toFinset) ∧ Allowed 29 n s 4 (vector n B.toFinset) :=
  ⟨admissible h (by simp [candidates]),admissible h (by simp [candidates])⟩

theorem scores :
    score A.toFinset 0 = 0 ∧ score A.toFinset 1 = -29 ∧ score A.toFinset 2 = -174 ∧
    score A.toFinset 3 = -696 ∧ score A.toFinset 4 = -2236 ∧
    score A.toFinset 4 % 29 = 26 ∧ score B.toFinset 4 % 29 = 3 ∧
    score Ac.toFinset 4 % 29 = 3 ∧ score Bc.toFinset 4 % 29 = 26 := by
  decide +kernel

end Obstruction
