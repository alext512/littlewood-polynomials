import Sw.PoleProject

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {c r : Family}

def above (k i : ℕ) := (range k).filter (i < ·)

theorem split_coefficient (hd : d ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (prim : IsPrimitiveRoot z d) (hi : i < μ d) (c : Family) :
    extract s μ d i z (expansion s μ c) =
      c d z i * response s μ d i i z +
        ∑ j ∈ above (μ d) i, c d z j * response s μ d i j z := by
  rw [extract_response hd pos prim hi.le,←add_sum_erase (range (μ d)) _ (mem_range.mpr hi)]
  congr 1
  symm
  apply sum_subset
  · intro j hj
    exact mem_erase.mpr ⟨(mem_filter.mp hj).2.ne',(mem_filter.mp hj).1⟩
  intro j hj hj'
  obtain ⟨ne,inRange⟩ := mem_erase.mp hj
  have g : j < i := lt_of_le_of_ne (le_of_not_gt fun h => hj' (mem_filter.mpr ⟨inRange,h⟩)) ne
  rw [(diagonal (pos d hd) prim i).1 j g,mul_zero]

theorem solved (hd : d ∈ s) (pos : ∀ i ∈ s, 0 < i)
    (prim : IsPrimitiveRoot z d) (hi : i < μ d) (eq : expansion s μ c = u) :
    c d z i =
      (extract s μ d i z u - ∑ j ∈ above (μ d) i, c d z j * response s μ d i j z) /
        response s μ d i i z := by
  rw [←eq,split_coefficient hd pos prim hi,add_sub_cancel_right,
    mul_div_cancel_right₀ _ (diagonal_ne hd pos prim i)]

theorem unique (pos : ∀ i ∈ s, 0 < i) (eq : expansion s μ c = expansion s μ r)
    (hd : d ∈ s) (prim : IsPrimitiveRoot z d) (hi : i < μ d) : c d z i = r d z i := by
  generalize he : μ d-i = l
  induction l using Nat.strong_induction_on generalizing i with
  | h l ih =>
    have g : (∑ j ∈ above (μ d) i, c d z j * response s μ d i j z) =
        ∑ j ∈ above (μ d) i, r d z j * response s μ d i j z := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have j' := mem_range.mp a
      rw [ih (μ d-j) (by omega) j' rfl]
    rw [solved hd pos prim hi eq, g]
    exact (solved hd pos prim hi (rfl : expansion s μ r = _)).symm

end Poles

end
end Shortest.Frequency
