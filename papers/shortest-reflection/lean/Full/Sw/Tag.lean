import Sw.Inverse
import Sw.Book

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

abbrev Tag := ℕ × ℕ
def idx (v : Tag) := v.1^(v.2+1)
def tag (p j : ℕ) := (p,j)
def factor (v : Tag) := phi (idx v)

structure Frame where
  P : ℕ
  m : ℕ
  x : ℕ
  cap : ℕ
  cut : ℕ → ℕ
  pr : Nat.Prime P
  odd : 2 < P
  room : P^(m+1) ≤ 2^x
  pc : 0 < cap
  cc : cap ≤ 2^x
  antitone : Antitone cut

variable {v w : Tag} {p i j d k : ℕ} {s : Frame}

theorem idx_tag (p j : ℕ) : idx (tag p j) = p^(j+1) := rfl
theorem tag_parts (v : Tag) : tag v.1 v.2 = v := rfl

theorem idx_gt (a : Nat.Prime v.1) : 1 < idx v :=
  one_lt_pow₀ a.one_lt (by omega)

theorem idx_dvd (v : Tag) : v.1 ∣ idx v := by
  rw [idx,pow_succ]; exact dvd_mul_left _ _

theorem idx_same (a : Nat.Prime v.1) (b : Nat.Prime w.1)
    (div : idx v ∣ idx w) : v.1 = w.1 :=
  (Nat.prime_dvd_prime_iff_eq a b).mp (a.dvd_of_dvd_pow ((idx_dvd v).trans div))

theorem idx_inj (a : Nat.Prime v.1) (b : Nat.Prime w.1)
    (eq : idx v = idx w) : v = w := by
  have e := idx_same a b (dvd_of_eq eq)
  refine Prod.ext e ?_
  rw [idx,idx,e] at eq
  exact Nat.succ.inj (Nat.pow_right_injective b.one_lt eq)

def Frame.Q (s : Frame) := s.P^(s.m+1)
def Frame.U (s : Frame) := 2^s.x
def Frame.endTag (s : Frame) := tag s.P s.m
def Frame.tests (s : Frame) : Finset Tag :=
  ((band s.U) ×ˢ range s.x).filter fun v =>
     Nat.Prime v.1 ∧ idx v ≤ s.U ∧ (v.1=s.P → v.2 ≤ s.m)

theorem Frame.member :
    v ∈ s.tests ↔ Nat.Prime v.1 ∧ idx v ≤ s.U ∧ (v.1=s.P → v.2 ≤ s.m) := by
  rw [Frame.tests,mem_filter,mem_product,mem_band,mem_range]
  refine ⟨And.right,fun h => ⟨⟨⟨h.1.one_lt,?_⟩,?_⟩,h⟩⟩
  · exact (Nat.le_self_pow (by omega : v.2+1 ≠ 0) v.1).trans h.2.1
  · have u : 2^(v.2+1) ≤ 2^s.x := (Nat.pow_le_pow_left h.1.two_le _).trans h.2.1
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp u

theorem Frame.end_mem (s : Frame) : s.endTag ∈ s.tests :=
  Frame.member.mpr ⟨s.pr,s.room,fun _ => le_rfl⟩

theorem test_band (h : v ∈ s.tests) : idx v ∈ band s.U :=
  mem_band.mpr ⟨idx_gt (Frame.member.mp h).1,(Frame.member.mp h).2.1⟩

theorem Frame.unique (s : Frame) : Set.InjOn idx s.tests := fun _ h _ g =>
  idx_inj (Frame.member.mp h).1 (Frame.member.mp g).1

theorem Frame.card (s : Frame) : s.tests.card ≤ s.U := by
  rw [← card_image_of_injOn s.unique,← orders_card s.U]
  apply card_le_card
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  exact (mem_erase.mp (test_band hv)).2

end
end Shortest.Frequency
