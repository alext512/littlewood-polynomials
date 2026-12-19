import Symmetry.Conclusion

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A witnessing set A specifies the bipartition A and [n] ∖ A.
The two power sums here are natural numbers, including at exponent zero. -/

open Obstruction

def EqualPowers (n : ℕ) (A : Finset ℕ) (t : ℕ) : Prop :=
  (∑ i ∈ A, i^t) = ∑ i ∈ range n \ A, i^t
def Equipowerful (n k : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ range n ∧ ∀ t < k, EqualPowers n A t
def SetMirror (n k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ i < n, (n-1-i ∈ A ↔ if k%2 = 0 then i ∈ A else i ∉ A)
def encode (A : Finset ℕ) : Word := fun i => if i ∈ A then 1 else -1
def positives (n : ℕ) (u : Word) : Finset ℕ := (range n).filter (fun i => u i = 1)

variable {n k t : ℕ} {u : Word} {A : Finset ℕ}

theorem encode_signs (n : ℕ) (A : Finset ℕ) : Signs n (encode A) := by
  intro i _
  unfold encode
  split <;> simp

theorem equip_iff (sub : A ⊆ range n) :
    EqualPowers n A t ↔ moment n (encode A) t = 0 := by
  have E : moment n (encode A) t =
      ((∑ i ∈ A, i^t : ℕ):ℤ) - ((∑ i ∈ range n \ A, i^t : ℕ):ℤ) := by
    unfold moment
    rw [← sum_sdiff sub,sub_eq_add_neg,add_comm]
    push_cast
    rw [← sum_neg_distrib]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro i hi
      simp [encode,hi]
    · apply sum_congr rfl
      intro i hi
      simp [encode,(mem_sdiff.mp hi).2]
  rw [E,sub_eq_zero,Int.natCast_inj]
  rfl

theorem positives_iff (sg : Signs n u) :
    EqualPowers n (positives n u) t ↔ moment n u t = 0 := by
  rw [equip_iff (show positives n u ⊆ range n from filter_subset _ _)]
  have e : moment n (encode (positives n u)) t = moment n u t := by
    apply sum_congr rfl
    intro i hi
    rcases sg i (mem_range.mp hi) with h|h <;> simp [encode,positives,hi,h]
  rw [e]

theorem partition_failure (f : Failure n k) :
    (∃ A, Equipowerful n k A ∧ ¬ EqualPowers n A k) ∧
    (∀ j A, Equipowerful n j A → j ≤ k) ∧
    ¬ ∃ A, Equipowerful n k A ∧ SetMirror n k A := by
  obtain ⟨u,sg,h,e⟩ := f.maximumExact.1
  refine ⟨⟨positives n u,⟨filter_subset _ _,fun i hi =>
    (positives_iff sg).mpr (h i hi)⟩,fun eq => e ((positives_iff sg).mp eq)⟩,?_,?_⟩
  · intro j A p
    exact f.maximum.2 ⟨_,encode_signs n A,fun t ht => (equip_iff p.1).mp (p.2 t ht)⟩
  · rintro ⟨A,p,m⟩
    have H : Order n (encode A) k := fun i hi => (equip_iff p.1).mp (p.2 i hi)
    apply (f.forced _ (encode_signs n A) H).2
    intro i hi
    have t := m i hi
    rw [if_pos f.even] at t
    simp [encode,t]

end

end Symmetry
