import Nine.Exclusion
import Nine.Table
import Mathlib.Order.Bounds.Defs

namespace Nine
open Finset

/-! The two minima in each column. The universal bounds never assume reflection. -/

variable {g : ℕ} {r : Remainder} {c : Column} {d : Fin 9} {x : Vec}

theorem first_room : ∀ r c, C r c < unitCost 0 r := by decide +kernel

theorem mass_room : ∀ r c, relevant r → D c < unitCost 0 r := by decide +kernel

theorem first_at_target (m : member c d) (h : Profile g r d x)
    (e : proj x = target g r) : firstValue g r (C r c) ≤ first x := by
  obtain ⟨v,t,rfl⟩ := with_tests h m e
  exact (first_mono g r (correction_min t)).trans (first_lower g r v)

theorem mass_at_target (m : member c d) (h : Profile g r d x) (q : relevant r)
    (e : proj x = target g r) : massValue g r (D c) ≤ mass x := by
  obtain ⟨v,t,rfl⟩ := with_tests h m e
  exact (mass_mono g r (central_min t q)).trans (mass_lower g (relevant_odd q) t.flat)

theorem first_bound (m : member c d) (h : Profile g r d x) :
    firstValue g r (C r c) ≤ first x := by
  rcases le_total (firstValue g r (C r c)) (first x) with a|a
  · exact a
  rcases close_first m h (first_room r c) a with e|e
  · exact first_at_target m h e
  · rw [← first_neg]
    exact first_at_target m h.neg (by rw [proj_neg,e,neg_neg])

theorem mass_bound (m : member c d) (h : Profile g r d x) (q : relevant r) :
    massValue g r (D c) ≤ mass x := by
  rcases le_total (massValue g r (D c)) (mass x) with a|a
  · exact a
  rcases close_mass m h (relevant_odd q) (mass_room r c q) a with e|e
  · exact mass_at_target m h q e
  · rw [← mass_neg]
    exact mass_at_target m h.neg q (by rw [proj_neg,e,neg_neg])

def Usable (g : ℕ) (r : Remainder) (d : Fin 9) (reflect : Bool) (x : Vec) : Prop :=
  Profile g r d x ∧ (reflect = true → Mirror r x)

def costs (g : ℕ) (r : Remainder) (d : Fin 9) (reflect : Bool) (f : Vec → ℤ) : Set ℤ :=
  {a | ∃ x, Usable g r d reflect x ∧ f x = a}

theorem minima (g : ℕ) (r : Remainder) (m : member c d) (reflect : Bool) :
    IsLeast (costs g r d reflect first) (firstValue g r (C r c)) ∧
    (relevant r → IsLeast (costs g r d reflect mass) (massValue g r (D c))) := by
  have u : Usable g r d reflect (build g r (row r c)) :=
    ⟨table_profile g r m,fun _ => table_mirror _ _ _⟩
  refine ⟨⟨⟨_,u,table_first g r c⟩,?_⟩,
    fun q => ⟨⟨_,u,table_mass g q c⟩,?_⟩⟩
  · rintro a ⟨x,h,rfl⟩
    exact first_bound m h.1
  · rintro a ⟨x,h,rfl⟩
    exact mass_bound m h.1 q

theorem same_attainer (g : ℕ) (r : Remainder) (m : member c d) :
    ∃ x, Profile g r d x ∧ Mirror r x ∧ proj x = target g r ∧
      first x = firstValue g r (C r c) ∧ (∀ y, Profile g r d y → first x ≤ first y) ∧
      (relevant r → central x = power g * D c ∧ mass x = massValue g r (D c) ∧
        ∀ y, Profile g r d y → mass x ≤ mass y) := by
  refine ⟨_,table_profile g r m,table_mirror _ _ _,build_proj _ _ (row_flat _ _),
    table_first g r c,?_,fun q => ⟨?_,table_mass g q c,?_⟩⟩
  · intro y h
    rw [table_first g]
    exact first_bound m h
  · rw [central_build g (relevant_odd q),(table_costs r c).2 q]
  · intro y h
    rw [table_mass g q]
    exact mass_bound m h q

end Nine
