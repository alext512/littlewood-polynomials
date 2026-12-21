import Obstruction.Enumeration

namespace Obstruction
open Finset

/-! The projected search output has no repeated subset, even after
the ordering information in a list is discarded. -/

namespace Search

abbrev Rows := List (List ℕ)
def sets (L : Rows) := L.map (fun xs => xs.toFinset)
def family (L : Rows) := (sets L).toFinset

variable {n c t : ℕ} {S : Choice} {L : Rows}

theorem mem_sets : S ∈ sets L ↔ ∃ xs ∈ L, xs.toFinset = S := List.mem_map

theorem mem_gen : S ∈ sets (gen n c t) ↔ Fits n c t S := by
  rw [mem_sets]
  refine ⟨?_,complete⟩
  rintro ⟨_,h,rfl⟩
  exact (sound h).2

theorem lift_sets (n : ℕ) (L : Rows) :
    sets (L.map (n :: ·)) = (sets L).map (fun S => insert n S) := by
  simp [sets,List.map_map,Function.comp_def]

theorem cases_disjoint (n c t a b : ℕ) :
    (sets (gen n c t)).Disjoint ((sets (gen n a b)).map (fun S => insert n S)) := by
  rw [List.disjoint_left]
  intro S hs hi
  obtain ⟨T,_,rfl⟩ := List.mem_map.mp hi
  exact top_out (mem_gen.mp hs).1 (mem_insert_self _ _)

theorem inject_insert {A B : Choice} (ha : Fits n c t A) (hb : Fits n c t B)
    (e : insert n A = insert n B) : A = B := by
  have he := congrArg (fun S : Choice => S.erase n) e
  simpa only [erase_insert (top_out ha.1),erase_insert (top_out hb.1)] using he

theorem distinct (n c t : ℕ) : (sets (gen n c t)).Nodup := by
  induction n generalizing c t with
  | zero =>
    rw [gen]
    split <;> simp [sets]
  | succ n ih =>
    rw [gen]
    split
    · simp [sets]
    split
    · exact ih _ _
    rw [show ∀ x y, sets (x ++ y) = sets x ++ sets y from
      fun _ _ => List.map_append, lift_sets, List.nodup_append]
    refine ⟨ih _ _,List.Nodup.map_on ?_ (ih _ _),cases_disjoint _ _ _ _ _⟩
    exact fun _ ha _ hb => inject_insert (mem_gen.mp ha) (mem_gen.mp hb)

theorem one_distinct : (sets one).Nodup := by
  rw [one, show ∀ x y, sets (x ++ y) = sets x ++ sets y from
    fun _ _ => List.map_append, List.nodup_append]
  refine ⟨distinct _ _ _,distinct _ _ _,?_⟩
  rw [List.disjoint_left]
  intro S ha hb
  have h := (mem_gen.mp ha).2.2.symm.trans (mem_gen.mp hb).2.2
  exact absurd h (by decide)

theorem filter_distinct (f : List ℕ → Bool) (h : (sets L).Nodup) :
    (sets (L.filter f)).Nodup :=
  h.sublist ((List.filter_sublist).map _)

theorem family_card (h : (sets L).Nodup) : (family L).card = L.length := by
  rw [family,List.toFinset_card_of_nodup h,sets,List.length_map]

theorem mem_family : S ∈ family L ↔ ∃ xs ∈ L, xs.toFinset = S :=
  List.mem_toFinset.trans mem_sets

end Search

end Obstruction
