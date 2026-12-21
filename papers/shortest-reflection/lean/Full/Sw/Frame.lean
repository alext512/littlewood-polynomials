import Sw.Tag

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v w : Tag} {p i j d k : ℕ} {s : Frame}

def Frame.Free (s : Frame) (v : Tag) : Prop :=
  v.1=s.P ∨ (v.1 ≠ 2 ∧ s.cut v.2 < v.1)

instance (s : Frame) (v : Tag) : Decidable (s.Free v) := by
  unfold Frame.Free; infer_instance

def Frame.count (s : Frame) (v : Tag) : ℕ :=
  if v.1=s.P then s.Q / idx v else if s.Free v then 1 else up s.cap (idx v).totient
def Frame.start (s : Frame) (v : Tag) := if s.Free v then s.count v-1 else s.count v
def Frame.flex (s : Frame) := s.tests.filter s.Free
def Frame.fresh (s : Frame) := s.flex.erase s.endTag
def Frame.mult (s : Frame) (f : Tag → ℕ) := ∏ v ∈ s.tests, factor v ^ f v
def Frame.beginning (s : Frame) (r : ℕ) := (X-1)^r * s.mult s.start
def Frame.cycle (s : Frame) := s.mult s.count
def Frame.complete (s : Frame) (r : ℕ) := (X-1)^r * s.cycle

theorem Frame.qpos (s : Frame) : 0 < s.Q := pow_pos s.pr.pos _
theorem Frame.uPos (s : Frame) : 0 < s.U := pow_pos (by decide : 0 < 2) _
theorem idx_pos (h : v ∈ s.tests) : 0 < idx v := Nat.zero_lt_of_lt (idx_gt (Frame.member.mp h).1)

theorem index_divides (h : v ∈ s.tests) (e : v.1 = s.P) : idx v ∣ s.Q := by
  rw [idx,e,Frame.Q]
  exact pow_dvd_pow _ (Nat.succ_le_succ ((Frame.member.mp h).2.2 e))

theorem Frame.end_count (s : Frame) : s.count s.endTag = 1 := by
  unfold Frame.count
  rw [if_pos (show s.endTag.1=s.P from rfl)]
  exact Nat.div_self s.qpos

theorem Frame.end_start (s : Frame) : s.start s.endTag = 0 := by
  rw [Frame.start,if_pos (show s.Free s.endTag from .inl rfl),s.end_count]

theorem count_pos (h : v ∈ s.tests) : 0 < s.count v := by
  rw [Frame.count]
  split
  next e => exact first_quot (index_divides h e) s.qpos
  next _ =>
    split
    · exact one_pos
    · have h' := (up_le (k:=s.cap) (Nat.totient_pos.mpr (idx_pos h))).mp le_rfl
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he,mul_zero] at h'
      exact (not_le_of_gt s.pc) h'

theorem Frame.margin (h : v ∈ s.tests) :
    (idx v).totient * s.count v ≤ 2*s.U := by
  have b := (Frame.member.mp h).2.1
  have l := (Nat.totient_le _).trans b
  rw [Frame.count]
  split
  next e =>
    have u := Nat.mul_le_mul_right (s.Q / idx v) (Nat.totient_le (idx v))
    rw [Nat.mul_div_cancel' (index_divides h e)] at u
    exact u.trans (le_trans s.room (by exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  next _ =>
    split
    · rw [mul_one]; omega
    · rw [mul_comm,up]
      have x := Nat.div_mul_le_self (s.cap+(idx v).totient-1) (idx v).totient
      have c : s.cap ≤ s.U := s.cc
      omega

theorem Frame.decrease (s : Frame) (v : Tag) : s.start v ≤ s.count v := by
  unfold Frame.start; split <;> omega

theorem Frame.full_step (h : v ∈ s.flex) : s.start v + 1 = s.count v := by
  rw [Frame.start,if_pos (mem_filter.mp h).2,Nat.sub_add_cancel (count_pos (mem_filter.mp h).1)]

theorem Frame.end_free (s : Frame) : s.endTag ∈ s.flex :=
  mem_filter.mpr ⟨s.end_mem,.inl rfl⟩

end
end Shortest.Frequency
