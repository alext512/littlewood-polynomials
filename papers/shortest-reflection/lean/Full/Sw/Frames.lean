import Sw.Support

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

theorem cut31_decreasing : Antitone cut31 := by
  have step (j : ℕ) : cut31 (j+1) ≤ cut31 j := by
    by_cases h : j ≤ 10
    · have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 11 ≤ j)
      rw [Nat.add_comm 11 z]
      exact le_refl 1
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (step j).trans ih

def frame31 : Frame where
  P := 31
  m := 3
  x := 25
  cap := 2^24
  cut := cut31
  pr := by decide
  odd := by decide
  room := by decide
  pc := by decide
  cc := by decide
  antitone := cut31_decreasing

theorem cut3_decreasing : Antitone cut3 := by
  have step (j : ℕ) : cut3 (j+1) ≤ cut3 j := by
    by_cases h : j ≤ 6
    · have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7 ≤ j)
      rw [Nat.add_comm 7 z]
      exact le_refl 1
  intro i j h
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (step j).trans ih

def frame3 : Frame where
  P := 3
  m := 7
  x := 18
  cap := 2^17
  cut := cut3
  pr := by decide
  odd := by decide
  room := by decide
  pc := by decide
  cc := by decide
  antitone := cut3_decreasing

end
end Shortest.Frequency
