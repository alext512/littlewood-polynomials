import Sw.Seed

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r : ℕ} {s : Frame}

theorem distinct_pay (hp : Nat.Prime v.1) (hq : Nat.Prime w.1) (ne : v.1 ≠ w.1) :
    LocalDiv (idx v) (factor w) 1 := by
  have g : Pays (idx v) (factor w) 1 := incomparable (Nat.zero_lt_of_lt (idx_gt hq))
    (Nat.zero_lt_of_lt (idx_gt hp)) (fun e => ne (idx_same hq hp e).symm)
    (fun e => ne (idx_same hp hq e))
  simpa only [Pays,Nat.cast_one,map_one,LocalDiv] using g

def Frame.weight (s : Frame) (v : Tag) :=
  if v.1=s.P then (idx v).totient*s.start v else 0
def Frame.need (s : Frame) (r : ℕ) := r + ∑ v ∈ s.tests, s.weight v

theorem Frame.local_factor (hv : v ∈ s.tests) :
    LocalDiv s.Q (factor v ^ s.start v) ((X-1)^s.weight v) := by
  by_cases f : v.1=s.P
  · rw [Frame.weight,if_pos f]
    rcases lt_or_eq_of_le ((Frame.member.mp hv).2.2 f) with lt|eq
    · have h := (lower_phi_inv s.pr (rfl : s.Q = s.P^(s.m+1)) lt).pow (s.start v)
      rw [←pow_mul] at h
      rw [factor,idx,f]
      exact h
    · have same : v = s.endTag := Prod.ext f eq
      rw [same,s.end_start,mul_zero,pow_zero,pow_zero]
      exact .refl _ _
  · rw [Frame.weight,if_neg f,pow_zero]
    have h := (distinct_pay (v:=s.endTag) s.pr (Frame.member.mp hv).1 (Ne.symm f)).pow (s.start v)
    rwa [one_pow] at h

theorem Frame.local_need (s : Frame) (r : ℕ) :
    LocalDiv s.Q (s.beginning r) ((X-1)^s.need r) := by
  rw [Frame.need,pow_add,Frame.beginning]
  exact (LocalDiv.refl _ _).mul (LocalDiv.prod fun _ h => Frame.local_factor h)

theorem Frame.odd_payment (s : Frame) (r : ℕ) :
    ∃ b, Odd b ∧ Pays s.Q (s.beginning r) b := by
  have op : Odd s.P := s.pr.odd_of_ne_two s.odd.ne'
  let j := up (s.need r) s.Q.totient
  refine ⟨s.P^j,op.pow,?_⟩
  have h := (s.local_need r).trans (regular_cost s.pr
    (rfl : s.Q=s.P^(s.m+1)) (s.need r))
  unfold Pays
  rw [Nat.cast_pow,map_pow]
  exact h

theorem Frame.initial (s : Frame) {n : ℕ} {S : ℤ[X]} (main : LocalDiv s.Q ((X-1)^s.need r) S)
    (target : Compatible n s.Q S)
    (div : reduce 2 (s.beginning r) ∣ reduce 2 (layer n 1))
    (fit : r+2*s.U^2+s.U ≤ n) :
    ∃ W, (s.beginning r).natDegree+W.natDegree < n ∧
      Parity n (s.beginning r*W) ∧ phi s.Q ∣ S-s.beginning r*W := by
  have g := natDegree_le_of_dvd (s.begin_dvd r) (s.complete_monic r).ne_zero
  have l := Nat.add_le_add (g.trans (s.degree r)) (show s.Q ≤ s.U from s.room)
  obtain ⟨b,o,p⟩ := s.odd_payment r
  exact odd_polynomial s.qpos (s.beginning_monic r) (l.trans fit) div o p
    ((s.local_need r).trans main) target

end
end Shortest.Frequency
