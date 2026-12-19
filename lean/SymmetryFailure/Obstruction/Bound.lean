import Obstruction.Translate

namespace Obstruction
open Finset

/-! No admissible fifth test. The sharp upper bound and the four
class vectors follow for literal sign words. -/

open Search

variable {n s k : ℕ} {u z : Word}

theorem obstruction (h : Layout n s) : ¬ Allowed 29 n s 5 z := by
  intro a
  have b := projection h a
  have hc : positive (readBlock n z) ∈ survivors 4 := (pattern_iff b.signs).mp b
  rw [Search.none] at hc
  simp at hc

theorem upper (h : Layout n s) (sig : Signs n u) (o : Order n u k) :
    k ≤ 28*s+4 := by
  apply le_of_not_gt
  intro gt
  obtain ⟨z,_,a,_⟩ := read_order h sig
    (o.weaken (show 28*s+5 ≤ k by omega)) (by decide) (by decide)
  exact obstruction h a

theorem exact_at (h : Layout n s) (sig : Signs n u) (o : Order n u (28*s+4)) :
    Exact n u (28*s+4) := by
  refine ⟨o,?_⟩
  intro e
  have more : Order n u (28*s+5) := by
    intro i hi
    rcases (by omega : i < 28*s+4 ∨ i = 28*s+4) with l|rfl
    · exact o _ l
    · exact e
  have le := upper h sig more
  omega

theorem read_unique (h : Layout n s) (sig : Signs n u) (o : Order n u (28*s+4)) :
    ∃! S, S ∈ candidates ∧ Reads 29 n s u (vector n S) := by
  obtain ⟨z,d,a,_⟩ := read_order h sig o (by decide) (by decide)
  obtain ⟨S,⟨hs,e⟩,uniq⟩ := unique_vector h a
  refine ⟨S,⟨hs,?_⟩,?_⟩
  · intro i hi
    rw [d _ hi,e _ hi]
  · rintro T ⟨ht,d2⟩
    refine uniq T ⟨ht,?_⟩
    intro i hi
    exact mul_left_cancel₀ (by positivity : (29:ℤ)^s ≠ 0) ((d _ hi).symm.trans (d2 _ hi))

theorem at_bound (h : Layout n s) (sig : Signs n u) (o : Order n u (28*s+4)) :
    Exact n u (28*s+4) ∧ ¬Symmetric n u ∧
    ∃! S, S ∈ candidates ∧ Reads 29 n s u (vector n S) :=
  ⟨exact_at h sig o,asymmetric h sig (o.weaken (by omega)),read_unique h sig o⟩

end Obstruction
