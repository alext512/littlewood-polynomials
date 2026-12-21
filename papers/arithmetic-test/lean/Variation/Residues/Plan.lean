import Residues.Slots
import Mathlib.Algebra.BigOperators.Finsupp.Basic

open Finset
namespace Residues

/-- Single factors followed by one factor for each unordered pair. -/
noncomputable def schedule (D : Finset ℕ) :=
  D.toList ++ D.toList.flatMap fun p =>
    (D.toList.filter (fun q => decide (p < q))).map fun q => p*q

theorem mem_schedule {D : Finset ℕ} {n : ℕ} :
    n ∈ schedule D ↔ n ∈ D ∨ ∃ p ∈ D, ∃ q ∈ D, p < q ∧ p*q = n := by
  simp only [schedule,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Finset.mem_toList]
  simp only [and_assoc]

theorem single_factor {p : ℕ} {D : Finset ℕ} (a : p ∈ D) : p ∈ schedule D :=
  mem_schedule.mpr (.inl a)

theorem pair_factor {p q : ℕ} {D : Finset ℕ}
    (a : p ∈ D) (b : q ∈ D) (ne : p ≠ q) : p*q ∈ schedule D := by
  apply mem_schedule.mpr
  rcases lt_or_gt_of_ne ne with l|g
  · exact .inr ⟨p,a,q,b,l,rfl⟩
  · exact .inr ⟨q,b,p,a,g,Nat.mul_comm _ _⟩

end Residues
