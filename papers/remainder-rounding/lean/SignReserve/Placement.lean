import SignReserve.Install

namespace SignReserve
open Finset Polynomial
noncomputable section

variable {r : ℕ} {V : ℕ → ZV r} {S T : Finset ℕ} {x y : ZV r}

theorem SignedOn.empty (V : ℕ → ZV r) : SignedOn V ∅ 0 :=
  ⟨0,by simp, by simp⟩

theorem SignedOn.flip (h : SignedOn V S x) : SignedOn V S (-x) := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨fun i => -f i,fun i hi => (hf i hi).neg,by simp only [neg_smul,sum_neg_distrib,eq]⟩

theorem SignedOn.sign (h : SignedOn V S x) {c : ℤ} (hc : Bit c) :
    SignedOn V S (c • x) := by
  rcases hc with rfl|rfl
  · simpa using h
  · simpa using h.flip

theorem SignedOn.join (h : SignedOn V S x) (k : SignedOn V T y) (dis : Disjoint S T) :
    SignedOn V (S ∪ T) (x+y) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  let F (i) := if i ∈ S then f i else g i
  have fs (i) (hi : i ∈ S) : F i = f i := if_pos hi
  have ft (i) (hi : i ∈ T) : F i = g i :=
    if_neg (fun x => disjoint_left.mp dis x hi)
  refine ⟨F,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with a|a
    · rw [fs i a]; exact hf i a
    · rw [ft i a]; exact hg i a
  · rw [sum_union dis,←ef,←eg]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [fs i hi])
      (sum_congr rfl fun i hi => by rw [ft i hi])

variable {L G : ℤ[X]} {d n : ℕ} {B : Finset ℕ}

/-- Greedy construction. All labelled copies are allocated before their signs. -/
theorem placement (h : Signed L d) (g : GcdOf L d G)
    {ι : Type} (j : ι → ℕ) (hj : ∀ i, j i < n) (I : Finset ι)
    (room : 16*d^2*(d*I.card + B.card + 1) ≤ n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ Disjoint S B ∧ S.card ≤ d*I.card ∧
      ∀ c : ι → ℤ, (∀ i ∈ I, Bit (c i)) →
        SignedOn (column G) S (∑ i ∈ I, c i • column G (j i)) := by
  classical
  have ok := install_spec h g j hj I.toList I.nodup_toList (by simpa using room)
  refine ⟨_,ok.sites,ok.apart,by simpa using ok.count, fun c hc => ?_⟩
  have ⟨b,e⟩ := ok.emit c (fun i hi => hc i (mem_toList.mp hi))
  exact ⟨_,b,by simpa using e⟩

end

def digit (u : ℕ) (c : ℤ) (i : Fin (2*u)) : ℤ :=
  if i.val < ((u:ℤ)+c).toNat then 1 else -1

theorem digit_bit (u : ℕ) (c : ℤ) (i : Fin (2*u)) : Bit (digit u c i) := by
  unfold digit
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem digit_total (u : ℕ) (c : ℤ) (hc : |c| ≤ u) :
    ∑ i, digit u c i = 2*c := by
  have ⟨low,high⟩ := abs_le.mp hc
  let a := ((u:ℤ)+c).toNat
  have ha : (a:ℤ) = (u:ℤ)+c := Int.toNat_of_nonneg (by omega)
  have size : a ≤ 2*u := by omega
  let F (i : ℕ) : ℤ := if i < a then 1 else -1
  change ∑ i : Fin (2*u), F i.val = 2*c
  rw [Fin.sum_univ_eq_sum_range F]
  have split : (∑ i ∈ range (2*u), F i) =
      (∑ i ∈ range a, F i) + ∑ i ∈ range (2*u-a), F (a+i) := by
    rw [← sum_range_add, Nat.add_sub_of_le size]
  have left : ∑ i ∈ range a, F i = ∑ _i ∈ range a, (1:ℤ) :=
    sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
  have right : ∑ i ∈ range (2*u-a), F (a+i) = ∑ _i ∈ range (2*u-a), (-1:ℤ) :=
    sum_congr rfl (fun i _ => if_neg (by omega))
  rw [split,left,right,sum_const,sum_const,card_range,card_range,nsmul_eq_mul,nsmul_eq_mul]
  omega

theorem digit_row (u : ℕ) (c : ℤ) (hc : |c| ≤ u) :
    ∃ f : Fin (2*u) → ℤ, (∀ i, Bit (f i)) ∧ ∑ i, f i = 2*c :=
  ⟨digit u c,digit_bit u c,digit_total u c hc⟩

end SignReserve
