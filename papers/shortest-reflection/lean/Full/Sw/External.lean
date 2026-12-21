import Sw.Inner

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k r n : ℕ} {s : Frame}

theorem Frame.external_start (hv : v ∈ s.flex) (e : v.1 ≠ s.P) : s.start v = 0 := by
  have g := (mem_filter.mp hv).2
  rw [Frame.start,if_pos g,Frame.count,if_neg e,if_pos g]

theorem Frame.external_one (hv : v ∈ s.flex) (e : v.1 ≠ s.P) :
    v.1 ≠ 2 ∧ s.cut v.2 < v.1 := (mem_filter.mp hv).2.resolve_left e

theorem Frame.external_lower (s : Frame) (hv : v ∈ s.flex) (e : v.1 ≠ s.P)
    (hw : w ∈ s.other v) (l : w.2 < v.2) :
    (idx w).totient*s.count w ≤ (idx v).totient*(up s.cap (idx v).totient + 1) := by
  have h := (mem_filter.mp hv).1
  have eq := (mem_filter.mp hw).2
  have hp := (Frame.member.mp h).1
  have m : (idx w).totient ≤ (idx v).totient := by
    rw [idx,idx,eq,Nat.totient_prime_pow hp (Nat.succ_pos w.2),
      Nat.totient_prime_pow hp (Nat.succ_pos v.2),Nat.succ_sub_one,Nat.succ_sub_one]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos l.le)
  have f := (up_le (k:=s.cap) (Nat.totient_pos.mpr (idx_pos h))).mp le_rfl
  rw [Frame.count,if_neg (show w.1 ≠ s.P from fun z => e (eq.symm.trans z)),Nat.mul_succ]
  split
  · rw [mul_one]; omega
  · rw [up,mul_comm (idx w).totient]
    have := Nat.div_mul_le_self (s.cap+(idx w).totient-1) (idx w).totient
    omega

theorem Frame.external_peer (hv : v ∈ s.flex) (e : v.1 ≠ s.P) (hw : w ∈ s.other v) :
    LocalDiv (idx v) (factor w ^ s.count w) (C (v.1:ℤ)^(up s.cap (idx v).totient + 1)) := by
  have hp := (Frame.member.mp (mem_filter.mp hv).1).1
  have eq := (mem_filter.mp hw).2
  have rel : idx w = v.1^(w.2+1) := by rw [idx,eq]
  rw [factor,rel]
  rcases lt_or_gt_of_ne (Frame.other_lt hw).2 with lt|lt
  · have g := s.external_lower hv e hw lt
    rw [rel] at g
    exact primary_cost hp rfl lt g
  · obtain ⟨ne,cut⟩ := Frame.external_one hv e
    have same : s.Free w :=
      .inr ⟨fun f => ne (eq.symm.trans f),lt_of_le_of_lt (s.antitone lt.le) (cut.trans_eq eq.symm)⟩
    rw [Frame.count,if_neg (show w.1 ≠ s.P from fun z => e (eq.symm.trans z)),if_pos same,pow_one]
    exact (upper_phi hp rfl lt).right (dvd_pow_self _ (Nat.succ_ne_zero _))

def Frame.outside (s : Frame) (r : ℕ) (v : Tag) :=
  up r (idx v).totient + if s.U < v.1^2 then 0 else s.x*(up s.cap (idx v).totient + 1)

theorem Frame.external_cost (hv : v ∈ s.flex) (e : v.1 ≠ s.P) (r : ℕ) :
    Tuned s v r (s.outside r v) := by
  have g := Frame.rest_cost (g:=fun _ => up s.cap (idx v).totient + 1)
    (mem_filter.mp hv).1 r (fun _ hw => Frame.external_peer hv e hw)
  rw [sum_const,smul_eq_mul] at g
  rw [Tuned,Frame.outside,Frame.external_start hv e,pow_zero,mul_one]
  refine g.right (pow_dvd_pow _ (Nat.add_le_add_left ?_ _))
  split
  next b =>
    have z {w : Tag} (a : w ∈ s.tests) (eq : w.1=v.1) : w.2 = 0 := by
      by_contra! h
      have l := Nat.pow_le_pow_right (Frame.member.mp a).1.pos (show 2 ≤ w.2+1 by omega)
      rw [←eq] at b
      exact (not_le_of_gt b) (l.trans (Frame.member.mp a).2.1)
    have emp : s.other v = ∅ := by
      ext w
      refine iff_of_false ?_ (by simp)
      intro hw
      obtain ⟨a,eq⟩ := mem_filter.mp hw
      exact (Frame.other_lt hw).2 ((z (mem_erase.mp a).2 eq).trans (z (mem_filter.mp hv).1 rfl).symm)
    rw [emp,card_empty,zero_mul]
  next => exact Nat.mul_le_mul_right _ (s.other_sum v)

def Frame.bill (s : Frame) (r : ℕ) (v : Tag) :=
  if v.1=s.P then up r (idx v).totient + v.2*s.count v else s.outside r v

theorem Frame.tuned (hv : v ∈ s.flex) (r : ℕ) : Tuned s v r (s.bill r v) := by
  rw [Frame.bill]
  split
  next e => exact Frame.special_cost (mem_filter.mp hv).1 e r
  next e => exact Frame.external_cost hv e r

end
end Shortest.Frequency
