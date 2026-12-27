import SignReserve.Direction

namespace SignReserve
open Finset
noncomputable section

/- Some coordinates are constrained to the unit box. Freeze those at a
boundary as well as unconstrained coordinates that are already zero. -/
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : Finset ι} {f c : ι → ℝ}

def movable (B : Finset ι) (f : ι → ℝ) :=
  univ.filter fun i => if i ∈ B then |f i| < 1 else f i ≠ 0

def Within (B : Finset ι) (f : ι → ℝ) := ∀ i ∈ B, |f i| ≤ 1

theorem movable_iff (i : ι) :
    i ∈ movable B f ↔ if i ∈ B then |f i| < 1 else f i ≠ 0 := by
  simp [movable]

theorem fewer (ok : Within B f) (supp : ∀ i, c i ≠ 0 → i ∈ movable B f)
    (any : ∃ i, c i ≠ 0) :
    ∃ t : ℝ, Within B (fun i => f i+t*c i) ∧
      (movable B (fun i => f i+t*c i)).card < (movable B f).card := by
  have sub (t : ℝ) : movable B (fun i => f i+t*c i) ⊆ movable B f := by
    intro i hi
    by_cases zero : c i = 0
    · simp only [movable_iff,zero,mul_zero,add_zero] at hi
      exact (movable_iff i).mpr hi
    · exact supp i zero
  let T := B.filter fun i => c i ≠ 0
  by_cases ex : T.Nonempty
  · have int (i) (hi : i ∈ T) : |f i| < 1 := by
      obtain ⟨hb,nz⟩ := mem_filter.mp hi
      simpa only [movable_iff,if_pos hb] using supp i nz
    obtain ⟨a,ha,first⟩ := T.exists_min_image (fun x => boundaryTime (f x) (c x)) ex
    obtain ⟨ab,nz⟩ := mem_filter.mp ha
    obtain ⟨pos,eq,_⟩ := boundaryTime_spec (int a ha) nz
    refine ⟨boundaryTime (f a) (c a),?_,card_lt_card ⟨sub _,fun rev => ?_⟩⟩
    · intro i bi
      by_cases z : c i = 0
      · simpa only [z,mul_zero,add_zero] using ok i bi
      have ti : i ∈ T := mem_filter.mpr ⟨bi,z⟩
      exact (boundaryTime_spec (int i ti) z).2.2 _ pos.le (first i ti)
    · have h := rev (supp a nz)
      simp only [movable_iff,if_pos ab,eq,lt_self_iff_false] at h
  · have zero (i) (bi : i ∈ B) : c i = 0 := by
      by_contra nz
      exact ex ⟨i,mem_filter.mpr ⟨bi,nz⟩⟩
    obtain ⟨i,nz⟩ := any
    have out : i ∉ B := fun bi => nz (zero i bi)
    refine ⟨-f i/c i,?_,card_lt_card ⟨sub _,fun rev => ?_⟩⟩
    · intro j bj
      simpa only [zero j bj,mul_zero,add_zero] using ok j bj
    · have h := rev (supp i nz)
      simp [movable_iff,out,div_mul_cancel₀ _ nz] at h

end
end SignReserve
