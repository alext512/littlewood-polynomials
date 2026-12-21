import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open Finset
namespace Residues
noncomputable section

/-- All input and output sequences live on the integers. -/
abbrev Seq (K : Type*) [Zero K] := ℤ →₀ K

variable {K : Type*} [Field K]

def score (u : Seq K) (f : ℤ → K) : K := u.sum fun i x => x * f i

def mass (u : Seq K) := score u (fun _ => 1)

def select (a j : ℤ) : K := if j = a then 1 else 0

def modulate (u : Seq K) (g : ℤ → K) : Seq K :=
  u.sum fun i x => Finsupp.single i (x * g i)

theorem score_eq (u : Seq K) (f : ℤ → K) :
    score u f = ∑ i ∈ u.support, u i * f i := rfl

theorem score_add (u v : Seq K) (f : ℤ → K) :
    score (u+v) f = score u f + score v f :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem score_single (i : ℤ) (x : K) (f : ℤ → K) :
    score (Finsupp.single i x) f = x * f i :=
  Finsupp.sum_single_index (zero_mul _)

theorem off (u : Seq K) (a : ℤ) (h : a ∉ u.support) : u a = 0 := by
  by_contra e
  exact h (Finsupp.mem_support_iff.mpr e)

theorem score_select (u : Seq K) (a : ℤ) : score u (select a) = u a := by
  simp only [score_eq,select,mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · rfl
  · exact (off _ _ ‹_›).symm

theorem score_modulate (u : Seq K) (g f : ℤ → K) :
    score (modulate u g) f = score u (fun i => g i * f i) := by
  unfold score modulate
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  change u.sum (fun i y => score (Finsupp.single i (y*g i)) f) = _
  simp only [score_single,mul_assoc]

theorem modulate_value (u : Seq K) (g : ℤ → K) (j : ℤ) :
    modulate u g j = u j * g j := by
  rw [← score_select,score_modulate]
  simp only [score_eq,select,mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · rfl
  · rw [off _ _ ‹_›,zero_mul]

theorem score_scale (u : Seq K) (T : ℤ → K) (c : K) :
    score u (fun i => T i * c) = score u T * c := by
  simp only [score_eq,sum_mul,mul_assoc]

theorem score_sum {ι : Type*} (u : Seq K) (s : Finset ι) (g : ι → ℤ → K) :
    score u (fun i => ∑ x ∈ s, g x i) = ∑ x ∈ s, score u (g x) := by
  simp only [score_eq,mul_sum]
  exact sum_comm

end
end Residues
