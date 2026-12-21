import Sw.Enumerated
import Sw.ClassTest
import Block14.Exhibits

open Finset Block14
namespace Grid31

/-- First bit negates, second bit takes the reflected row. -/
def face (a b : Bool) : Word :=
  let v : Word := fun i => seed (if b then mate 20 i else i)
  if a then -v else v

def matchesRow (a : Candidate) (f : Word) :=
  every (fun i => decide (entry a i = f i)) 31

def inFour (z : Candidate) :=
  decide (mass z ≠ 0) || matchesRow z (face false false) ||
  matchesRow z (face false true) || matchesRow z (face true false) ||
  matchesRow z (face true true)

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem g3check : Checked G3 20 4 14 0 := audit (by decide +kernel)

theorem g3list : G3.keep.all inFour = true := by decide +kernel

theorem g3member {z : Candidate} (hz : z ∈ G3.keep) (h : mass z = 0) :
    ∃ a b, ∀ i < 31, entry z i = face a b i := by
  have v := List.all_eq_true.mp g3list z hz
  have aux {a b} (e : matchesRow z (face a b) = true) :
      ∃ a b, ∀ i < 31, entry z i = face a b i :=
    ⟨a,b,fun i hi => of_decide_eq_true (every_eq e i hi)⟩
  simp only [inFour,Bool.or_eq_true,decide_eq_true_eq] at v
  rcases v with (((r|u)|u)|u)|u
  · exact (r h).elim
  all_goals exact aux u

theorem g3complete {z : Word} (h : Wins 20 4 14 0 z) :
    ∃ a b, ∀ i < 31, z i = face a b i := by
  obtain ⟨q,hq,h0,eq⟩ := survivors g3check g3probed h
  obtain ⟨a,b,e⟩ := g3member hq h0
  rcases eq with eq|eq
  · exact ⟨a,b,fun i hi => (eq i hi).trans (e i hi)⟩
  refine ⟨!a,b,fun i hi => ?_⟩
  rw [eq i hi,e i hi]
  cases a <;> simp [face]

theorem face_value (a b : Bool) :
    moment 14 (face a b) % 31 = if a then 29 else 2 := by
  have x : tot (fun i => (bin i 14:ℤ)*face a b i) 31 % 31 =
      if a then 29 else 2 := by cases a <;> cases b <;> decide +kernel
  simpa only [tot_eq,bin_eq,moment] using x

theorem face_valid (a b : Bool) : Pass 20 4 (face a b) := by
  cases a <;> cases b <;>
    exact checked_pass (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem face_unique {a b c d : Bool} (h : face a b 0 = face c d 0) : a = c ∧ b = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide +kernel

theorem g3end : ¬Possible 20 4 15 0 := by
  rintro ⟨z,m,hz⟩
  obtain ⟨a,b,h⟩ := g3complete (z:=z)
    ⟨⟨m.pos,fun i hi => m.low i (by omega),m.law⟩,hz⟩
  have e := m.low 14 (by decide)
  rw [moment,sum_congr rfl (fun i hi => congrArg ((i.choose 14:ℤ)*·)
    (h i (mem_range.mp hi))),Int.dvd_iff_emod_eq_zero] at e
  change moment 14 (face a b)%31 = 0 at e
  rw [face_value] at e
  split at e <;> contradiction

end Grid31
