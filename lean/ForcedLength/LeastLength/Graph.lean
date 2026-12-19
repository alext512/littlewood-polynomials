import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace LeastLength
open Finset

/-! A finite weighted step function. The horizontal variable is the
logarithm of length. Jump prices reverse the paper's v coordinate. -/

noncomputable section

structure Graph (ι : Type*) where
  rows : Finset ι
  jump : ι → ℝ
  weight : ι → ℝ
  active : rows.Nonempty
  jump_pos : ∀ i ∈ rows, 0 < jump i
  weight_pos : ∀ i ∈ rows, 0 < weight i

namespace Graph

variable {ι : Type*} (G : Graph ι) {x y : ℝ}

def strict (x : ℝ) := G.rows.filter (fun i => x < G.jump i)
def closed (x : ℝ) := G.rows.filter (fun i => x ≤ G.jump i)
def low (x : ℝ) := ∑ i ∈ G.strict x, G.weight i
def high (x : ℝ) := ∑ i ∈ G.closed x, G.weight i
def feasible : Set ℝ := {x | 0 < x ∧ G.low x ≤ x}
def mu := sInf G.feasible

theorem mono_sum {s t : Finset ι} (h : s ⊆ t) (inside : t ⊆ G.rows) :
    ∑ i ∈ s, G.weight i ≤ ∑ i ∈ t, G.weight i :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => (G.weight_pos i (inside hi)).le)

theorem low_mono (h : x ≤ y) : G.low y ≤ G.low x :=
  G.mono_sum (fun _ hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,h.trans_lt (mem_filter.mp hi).2⟩) (filter_subset _ _)

theorem below (h : x < y) : G.high y ≤ G.low x :=
  G.mono_sum (fun _ hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,h.trans_le (mem_filter.mp hi).2⟩) (filter_subset _ _)

theorem bounded : BddBelow G.feasible := ⟨0,fun _ h => h.1.le⟩

theorem exists_feasible : G.feasible.Nonempty := by
  let c := ∑ i ∈ G.rows, G.weight i
  refine ⟨max 1 c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  exact (G.mono_sum (filter_subset _ _) (fun _ hi => hi)).trans (le_max_right _ _)

theorem entry_le {i : ι} (hi : i ∈ G.rows) : min (G.jump i) (G.weight i) ≤ G.mu := by
  apply le_csInf G.exists_feasible
  intro b ok
  rcases le_or_gt (G.jump i) b with le|lt
  · exact (min_le_left _ _).trans le
  have a : ∑ j ∈ ({i} : Finset ι), G.weight j ≤ G.low b :=
    G.mono_sum (singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,lt⟩)) (filter_subset _ _)
  rw [sum_singleton] at a
  exact (min_le_right _ _).trans (a.trans ok.2)

theorem positive : 0 < G.mu := by
  obtain ⟨i,hi⟩ := G.active
  exact (lt_min (G.jump_pos i hi) (G.weight_pos i hi)).trans_le (G.entry_le hi)

theorem right_gap (s : Finset ι) (h : x < y) :
    ∃ c, x < c ∧ c ≤ y ∧ ∀ i ∈ s, x < G.jump i → c ≤ G.jump i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y,h,le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,l,u,all⟩ := ih
    by_cases g : x < G.jump i
    · refine ⟨min c (G.jump i),lt_min l g,(min_le_left _ _).trans u,?_⟩
      intro j hj a
      rcases mem_insert.mp hj with rfl|e
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (all j e a)
    · refine ⟨c,l,u,?_⟩
      intro j hj a
      rcases mem_insert.mp hj with rfl|e
      · exact (g a).elim
      · exact all j e a

theorem left_gap (s : Finset ι) (h : x < y) :
    ∃ c, x ≤ c ∧ c < y ∧ ∀ i ∈ s, G.jump i < y → G.jump i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,le_rfl,h,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨c,l,u,all⟩ := ih
    by_cases g : G.jump i < y
    · refine ⟨max c (G.jump i),l.trans (le_max_left _ _),max_lt u g,?_⟩
      intro j hj a
      rcases mem_insert.mp hj with rfl|e
      · exact le_max_right _ _
      · exact (all j e a).trans (le_max_left _ _)
    · refine ⟨c,l,u,?_⟩
      intro j hj a
      rcases mem_insert.mp hj with rfl|e
      · exact (g a).elim
      · exact all j e a

theorem attained : G.low G.mu ≤ G.mu := by
  apply le_of_not_gt
  intro h
  obtain ⟨c,l,u,all⟩ := G.right_gap G.rows h
  obtain ⟨b,hb,bc⟩ := exists_lt_of_csInf_lt G.exists_feasible l
  have a : G.low G.mu ≤ G.low b := by
    apply G.mono_sum _ (filter_subset _ _)
    intro i hi
    obtain ⟨row,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨row,bc.trans_le (all i row r)⟩
  exact (not_lt_of_ge (u.trans (a.trans hb.2))) bc

theorem ceiling : G.mu ≤ G.high G.mu := by
  apply le_of_not_gt
  intro h
  have a : max 0 (G.high G.mu) < G.mu := max_lt G.positive h
  obtain ⟨c,l,u,all⟩ := G.left_gap G.rows a
  obtain ⟨b,cb,bm⟩ := exists_between u
  have low : G.low b ≤ G.high G.mu := by
    apply G.mono_sum _ (filter_subset _ _)
    intro i hi
    obtain ⟨row,r⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨row,le_of_not_gt fun lt =>
      (not_lt_of_ge (all i row lt)) (cb.trans r)⟩
  have mem : b ∈ G.feasible :=
    ⟨((le_max_left _ _).trans l).trans_lt cb,low.trans ((le_max_right _ _).trans (l.trans cb.le))⟩
  exact (not_lt_of_ge (csInf_le G.bounded mem)) bm

theorem test (hx : 0 < x) : G.low x ≤ x ↔ G.mu ≤ x := by
  constructor
  · exact fun h => csInf_le G.bounded (show x ∈ G.feasible from ⟨hx,h⟩)
  · exact fun h => (G.low_mono h).trans (G.attained.trans h)

/-- The graph includes the vertical segment at a price with ties. -/
theorem characterize (hx : 0 < x) :
    G.mu = x ↔ G.low x ≤ x ∧ x ≤ G.high x := by
  constructor
  · rintro rfl
    exact ⟨G.attained,G.ceiling⟩
  · rintro ⟨l,u⟩
    refine le_antisymm ((G.test hx).mp l) (le_of_not_gt ?_)
    intro h
    exact (not_lt_of_ge (u.trans ((G.below h).trans G.attained))) h

end Graph
end

end LeastLength
