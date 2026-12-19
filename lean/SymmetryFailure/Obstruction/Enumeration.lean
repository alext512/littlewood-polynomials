import Obstruction.Search
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Obstruction
open Finset

/-! Coverage of the pruned search. Only the cardinality and the sum
of the positive positions are used to prune a branch. -/

namespace Search

abbrev Choice := Finset ℕ
def Fits (n c t : ℕ) (S : Choice) :=
  S ⊆ range n ∧ S.card = c ∧ ∑ j ∈ S, j = t

variable {n c t : ℕ} {S : Choice} {xs : List ℕ}

theorem top_out (h : S ⊆ range n) : n ∉ S :=
  fun i => (Nat.lt_irrefl n) (mem_range.mp (h i))

theorem Fits.less (h : Fits n c t S) : Fits (n+1) c t S :=
  ⟨h.1.trans (range_mono (Nat.le_succ n)),h.2⟩

theorem Fits.split (h : Fits (n+1) c t S) :
    Fits n c t S ∨
    ∃ T : Choice, S = insert n T ∧ ∃ a b, Fits n a b T ∧ c = a+1 ∧ t = n+b := by
  by_cases hn : n ∈ S
  · have eq := insert_erase hn
    have sub : S.erase n ⊆ range n := by
      intro i hi
      have ⟨ne,hmem⟩ := mem_erase.mp hi
      have := mem_range.mp (h.1 hmem)
      exact mem_range.mpr (by omega)
    refine Or.inr ⟨_,eq.symm,_,_,⟨sub,rfl,rfl⟩,?_,?_⟩
    · rw [← h.2.1]
      exact (congrArg card eq).symm.trans (card_insert_of_not_mem (not_mem_erase _ _))
    · rw [← h.2.2]
      exact (congrArg (fun U : Choice => ∑ j ∈ U, j) eq).symm.trans
        (sum_insert (not_mem_erase _ _))
  · left
    refine ⟨?_,h.2⟩
    intro i hi
    have ne : i ≠ n := by rintro rfl; exact hn hi
    have := mem_range.mp (h.1 hi)
    exact mem_range.mpr (by omega)

theorem Fits.bounds (h : Fits n c t S) :
    c ≤ n ∧ c*c ≤ 2*t+c ∧ 2*t+c*c+c ≤ 2*n*c := by
  induction n generalizing c t S with
  | zero =>
    have e : S = ∅ := by simpa using h.1
    have a := h.2
    rw [e, card_empty, sum_empty] at a
    obtain ⟨rfl,rfl⟩ := a
    simp
  | succ n ih =>
    rcases h.split with a|⟨T,rfl,c',t',a,rfl,rfl⟩
    · obtain ⟨d,l,u⟩ := ih a
      exact ⟨by omega,l,by nlinarith⟩
    · obtain ⟨d,l,u⟩ := ih a
      exact ⟨by omega,by nlinarith,by nlinarith⟩

theorem Fits.keep (h : Fits n c t S) :
    ¬ (n < c ∨ t < c*(c-1)/2 ∨ n*c < t+c*(c+1)/2) := by
  have ⟨a,b,d⟩ := h.bounds
  have e : c*(c-1) ≤ 2*t := by rw [Nat.mul_sub,Nat.mul_one]; omega
  rw [Nat.mul_add c c 1, Nat.mul_one]
  rw [mul_assoc 2 n c] at d
  omega

theorem complete (h : Fits n c t S) : ∃ xs ∈ gen n c t, xs.toFinset = S := by
  induction n generalizing S c t with
  | zero =>
    have e : S = ∅ := by simpa using h.1
    have a := h.2
    rw [e,card_empty,sum_empty] at a
    obtain ⟨rfl,rfl⟩ := a
    exact ⟨[],by simp [gen],by simp [e]⟩
  | succ n ih =>
    rw [gen, if_neg h.keep]
    rcases h.split with a|⟨T,rfl,c',t',a,rfl,rfl⟩
    · obtain ⟨xs,hx,he⟩ := ih a
      refine ⟨xs,?_,he⟩
      split
      · exact hx
      · exact List.mem_append_left _ hx
    · obtain ⟨xs,hx,he⟩ := ih a
      rw [if_neg (by omega : ¬ (c'+1 = 0 ∨ n+t' < n)), Nat.add_sub_cancel,
        Nat.add_sub_cancel_left]
      exact ⟨n::xs,List.mem_append_right _ (List.mem_map.mpr ⟨_,hx,rfl⟩),by simp [he]⟩

theorem sound (h : xs ∈ gen n c t) : xs.Nodup ∧ Fits n c t xs.toFinset := by
  induction n generalizing c t xs with
  | zero =>
    rw [gen] at h
    split at h
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      simp only [List.mem_singleton] at h
      rw [h]
      simp [Fits]
    · simp at h
  | succ n ih =>
    have lift (hx : xs ∈ gen n c t) := (ih hx).imp_right Fits.less
    rw [gen] at h
    split at h
    · simp at h
    split at h
    · exact lift h
    rename_i e
    rcases List.mem_append.mp h with l|u
    · exact lift l
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp u
    obtain ⟨nd,sub,a,b⟩ := ih hy
    have no := top_out sub
    rw [List.nodup_cons, List.toFinset_cons]
    refine ⟨⟨fun m => no (List.mem_toFinset.mpr m),nd⟩,?_,?_,?_⟩
    · rw [range_add_one]
      exact insert_subset_insert n sub
    · rw [card_insert_of_not_mem no, a]
      omega
    · rw [sum_insert no, b]
      omega

end Search

end Obstruction
