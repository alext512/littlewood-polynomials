import Obstruction.Vector
import Obstruction.Profiles
import Obstruction.Computation

namespace Obstruction
open Finset

/-! The search lists project onto precisely the finite families of
positive subsets that pass the binomial tests. -/

namespace Search

variable {S : Choice} {L : Rows}

theorem first_iff (S : Choice) :
    S ∈ survivors 1 ↔ Fits 18 9 62 S ∨ Fits 18 9 91 S := by
  rw [survivors, survivors, mem_filter, mem_powersetCard]
  have e : pass S 1 ↔ 2 * (∑ i ∈ S, i) % 29 = 153 % 29 := by
    simp only [pass, value, Nat.choose_one_right, show (18:ℕ).choose (1+1) = 153 by decide]
  rw [e]
  constructor
  · rintro ⟨⟨sub,card⟩,a⟩
    have d : Fits 18 9 (∑ i ∈ S, i) S := ⟨sub,card,rfl⟩
    have b := d.bounds
    rcases (by omega : (∑ i ∈ S, i) = 62 ∨ (∑ i ∈ S, i) = 91) with q|q
    · exact Or.inl ⟨sub,card,q⟩
    · exact Or.inr ⟨sub,card,q⟩
  · rintro (⟨sub,c,q⟩|⟨sub,c,q⟩) <;> exact ⟨⟨sub,c⟩,by rw [q]⟩

theorem family_one : family one = survivors 1 := by
  ext S
  rw [first_iff, family, List.mem_toFinset, one, sets, List.map_append, List.mem_append]
  exact or_congr mem_gen mem_gen

theorem check_iff {xs : List ℕ} (h : xs.Nodup) (t : ℕ) :
    check t xs = true ↔ pass xs.toFinset t := by
  rw [check,decide_eq_true_eq,pass,value,List.sum_toFinset _ h]
  rfl

theorem clean (h : ∀ xs ∈ L, List.Nodup xs) (t : ℕ) :
    ∀ xs ∈ L.filter (check t), List.Nodup xs :=
  fun _ hx => h _ (List.mem_filter.mp hx).1

theorem clean_one : ∀ xs ∈ one, List.Nodup xs := by
  intro xs h
  rcases List.mem_append.mp h with h|h <;> exact (sound h).1

theorem family_next (h : ∀ xs ∈ L, List.Nodup xs) {t : ℕ}
    (eq : family L = survivors t) :
    family (L.filter (check (t+1))) = survivors (t+1) := by
  ext S
  rw [survivors,mem_filter,← eq,mem_family,mem_family]
  constructor
  · rintro ⟨xs,hx,rfl⟩
    have ⟨hm,hc⟩ := List.mem_filter.mp hx
    exact ⟨⟨xs,hm,rfl⟩,(check_iff (h _ hm) _).mp hc⟩
  · rintro ⟨⟨xs,hx,rfl⟩,hp⟩
    exact ⟨xs,List.mem_filter.mpr ⟨hx,(check_iff (h _ hx) _).mpr hp⟩,rfl⟩

theorem family_two : family two = survivors 2 := family_next clean_one family_one
theorem family_three : family three = survivors 3 := family_next (clean clean_one 2) family_two
theorem family_four : family four = survivors 4 :=
  family_next (clean (clean clean_one 2) 3) family_three

theorem four_sets : survivors 3 = {A.toFinset,B.toFinset,Ac.toFinset,Bc.toFinset} := by
  rw [← family_three, computed.2.2.1]
  ext S
  simp [family,sets,or_comm,or_left_comm,or_assoc]

theorem none : survivors 4 = ∅ := by
  rw [← family_four, computed.2.2.2]
  rfl

theorem counts : (survivors 0).card = 48620 ∧ (survivors 1).card = 1564 ∧
    (survivors 2).card = 44 ∧ (survivors 3).card = 4 ∧ (survivors 4).card = 0 := by
  have two_nd : (sets two).Nodup := filter_distinct (check 2) one_distinct
  have three_nd : (sets three).Nodup := filter_distinct (check 3) two_nd
  rw [survivors, card_powersetCard, card_range, ← family_one, ← family_two,
    ← family_three, none, family_card one_distinct, family_card two_nd, family_card three_nd,
    computed.1, computed.2.1, third_length, card_empty]
  decide +kernel

theorem complements :
    Ac.toFinset = range 18 \ A.toFinset ∧ Bc.toFinset = range 18 \ B.toFinset := by
  decide +kernel

end Search

end Obstruction
