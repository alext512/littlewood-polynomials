import Sw.FourRows
import Block14.Decisive

open Finset Block14
namespace Grid31

def mistake : Candidate := [-3,-3,-3,-3,-3,-1,-3,-1,1,3,3,1,-1,-3,-1,-3,-3,-3,-3,-3,-2,-2,-2,-4,-4,-2,-4,-4,-2,-2,-2]
def spurious (b : Bool) : Word := if b then -entry mistake else entry mistake
def isExtra (a : Candidate) :=
  decide (mass a = 0) || matchesRow a (spurious false) || matchesRow a (spurious true)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem mistake_checks : seedTest 20 4 14 1 mistake = true ∧ mass mistake = -62 ∧
    G3.keep.all isExtra = true := by decide +kernel

theorem two_blocks (b : Bool) :
    Modular 20 4 (spurious b) ∧ Reflects 20 1 (spurious b) ∧
      (∑ i ∈ range 31, spurious b i) = if b then 62 else -62 := by
  have f := seed_good mistake_checks.1
  have g : Block 20 4 14 1 (spurious b) := by
    cases b
    · exact f
    exact f.minus
  refine ⟨⟨g.pos,g.low⟩,g.law.resolve_left (by decide),?_⟩
  have v := mistake_checks.2.1
  rw [mass,tot_eq] at v
  cases b <;> simp [spurious,sum_neg_distrib,v]

theorem spurious_complete {z : Word} (h : Modular 20 4 z)
    (ne : ∑ i ∈ range 31, z i ≠ 0) : ∃! b : Bool, ∀ i < 31, z i = spurious b i := by
  obtain ⟨a,ha,eq⟩ := g3check.complete g3probed (z:=z) ⟨h.1,h.2,Or.inl rfl⟩
  have nz : mass a ≠ 0 := by
    rw [mass,tot_eq]
    rcases eq with e|e
    · rw [sum_congr rfl (fun i hi => e i (mem_range.mp hi))] at ne; exact ne
    rw [sum_congr rfl (fun i hi => e i (mem_range.mp hi)),sum_neg_distrib] at ne
    exact neg_ne_zero.mp ne
  have l := List.all_eq_true.mp mistake_checks.2.2 a ha
  have f : ∃ b, ∀ i < 31, entry a i = spurious b i := by
    simp only [isExtra,Bool.or_eq_true,decide_eq_true_eq] at l
    rcases l with ((u|u)|u)
    · contradiction
    · exact ⟨false,fun i hi => of_decide_eq_true (every_eq u i hi)⟩
    exact ⟨true,fun i hi => of_decide_eq_true (every_eq u i hi)⟩
  obtain ⟨b,hb⟩ := f
  have y : ∃ b, ∀ i < 31, z i = spurious b i := by
    rcases eq with e|e
    · exact ⟨b,fun i hi => (e i hi).trans (hb i hi)⟩
    refine ⟨!b, fun i hi => ?_⟩
    rw [e i hi,hb i hi]
    cases b <;> simp [spurious]
  obtain ⟨b,hb⟩ := y
  refine ⟨b,hb,?_⟩
  intro c hc
  have e := (hc 0 (by decide)).symm.trans (hb 0 (by decide))
  cases b <;> cases c <;> revert e <;> decide +kernel

theorem spurious_palindrome {z : Word} (h : Modular 20 4 z) :
    Reflects 20 1 z ↔ ∃! b : Bool, ∀ i < 31, z i = spurious b i := by
  constructor
  · intro l
    exact spurious_complete h (fun e => no_reflection ⟨h,e⟩ (Or.inl l))
  rintro ⟨b,e,_⟩ i hi
  rw [e _ (mate_lt ..), e _ hi]
  exact (two_blocks b).2.1 i hi

end Grid31
