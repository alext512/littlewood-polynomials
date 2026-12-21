import Sw.Start

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r : ℕ} {s : Frame}

theorem Frame.primary_member (s : Frame) {i : ℕ} (u : i ≤ s.m) :
    tag s.P i ∈ s.tests :=
  Frame.member.mpr ⟨s.pr,(Nat.pow_le_pow_right s.pr.pos (Nat.succ_le_succ u)).trans s.room,
    fun _ => u⟩

theorem Frame.weight_sum (s : Frame) (r : ℕ) :
    s.need r = r + ∑ j ∈ range (s.m+1),
      (s.P^j*(s.P-1))*(s.Q/s.P^(j+1)-1) := by
  let I := (range (s.m+1)).image (tag s.P)
  have h : I ⊆ s.tests := by
    intro w hw
    obtain ⟨i,u,rfl⟩ := mem_image.mp hw
    exact s.primary_member (Nat.le_of_lt_succ (mem_range.mp u))
  have g : Set.InjOn (tag s.P) (range (s.m+1)) :=
    fun _ _ _ _ e => congrArg Prod.snd e
  have z (v : Tag) (a : v ∈ s.tests) (b : v ∉ I) : s.weight v = 0 := by
    have ne : v.1 ≠ s.P := by
      intro eq
      exact b (mem_image.mpr ⟨v.2,mem_range.mpr (Nat.lt_succ_of_le ((Frame.member.mp a).2.2 eq)),
        Prod.ext eq.symm rfl⟩)
    rw [Frame.weight,if_neg ne]
  rw [Frame.need,← sum_subset h z,sum_image g]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have eq : (tag s.P j).1=s.P := rfl
  rw [Frame.weight,if_pos eq,Frame.start,if_pos (show s.Free (tag s.P j) from .inl rfl),
    Frame.count,if_pos eq,idx_tag,Nat.totient_prime_pow s.pr (Nat.succ_pos j),Nat.succ_sub_one]

theorem need31 (r : ℕ) : frame31.need r = r+2651400 := by
  rw [Frame.weight_sum]
  congr 1

theorem need3 (r : ℕ) : frame3.need r = r+28432 := by
  rw [Frame.weight_sum]
  congr 1

end
end Shortest.Frequency
