import Reflection.Lengths
import Symmetry.Powers

/-! Exact orders, positive lengths and the stronger, either-sign version
of the shortest-witness question. Only indices less than n are read. -/
namespace Shortest
open Polynomial Finset Reflection

abbrev Word := ℕ → ℤ
noncomputable abbrev poly := Obstruction.polynomial

def EitherSign (n : ℕ) (f : Word) : Prop :=
  Signed n 1 f ∨ Signed n (-1) f

def Flexible (r n : ℕ) : Prop :=
  0 < n ∧ ∃ f, Signs n f ∧ Vanishes n r f ∧ EitherSign n f

def Failure (n r : ℕ) : Prop :=
  0 < r ∧ Requested r false n ∧ ∀ l, Flexible r l → n < l

variable {f : Word} {n r k : ℕ}

theorem order_iff : Vanishes n r f ↔ (X-1)^r ∣ poly n f :=
  Symmetry.divisibility

theorem exact_iff :
    Exact n r f ↔ (X-1)^r ∣ poly n f ∧ ¬(X-1)^(r+1) ∣ poly n f := by
  rw [← order_iff, ← order_iff]
  refine ⟨fun h => ⟨h.1,h.not_higher⟩,fun h => ⟨h.1,fun hz => h.2 ?_⟩⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · exact h.1 i lt
  · exact hz

theorem exact_either (h : Exact n r f) : EitherSign n f ↔ Prescribed n r f := by
  constructor
  · intro hs
    rcases hs with hs|hs <;> unfold Prescribed <;> rw [← h.sign hs] <;> exact hs
  · intro hs
    unfold Prescribed at hs
    rcases sign_cases r with a|a <;> rw [a] at hs
    · exact Or.inl hs
    · exact Or.inr hs

theorem order_small (hn : 0 < n) (hs : Signs n f) (ho : Vanishes n r f) : r < n := by
  by_contra h
  have hh : Obstruction.Order n f r := ho
  have hz := hh.column_zero (t:=n-1) (by omega)
  rw [Obstruction.column, sum_eq_single_of_mem (n-1) (mem_range.mpr (by omega))] at hz
  · rw [Nat.choose_self,Nat.cast_one,mul_one] at hz
    rcases hs (n-1) (by omega) with a|a <;> omega
  · intro j hj ne
    have := mem_range.mp hj
    rw [Nat.choose_eq_zero_of_lt (by omega : j < n-1),Nat.cast_zero,mul_zero]

theorem actual (hn : 0 < n) (hs : Signs n f) (ho : Vanishes n k f) :
    ∃ r, k ≤ r ∧ r < n ∧ Exact n r f := by
  have h : ∃ t, moment n f t ≠ 0 := by
    by_contra hh
    have o : Vanishes n n f := fun t _ => by
      by_contra bad
      exact hh ⟨t,bad⟩
    exact (lt_irrefl n) (order_small hn hs o)
  have he : Exact n (Nat.find h) f := by
    refine ⟨?_,Nat.find_spec h⟩
    intro t ht
    by_contra ne
    exact Nat.find_min h ht ne
  exact ⟨_,Nat.le_of_not_gt (fun lt => he.2 (ho _ lt)), order_small hn hs he.1, he⟩

theorem failure_of_witness (hk : 0 < k) (hn : 0 < n)
    (hw : ∃ f, Signs n f ∧ Vanishes n k f)
    (short : ∀ l, 0 < l → l < n → ∀ g, Signs l g → ¬Vanishes l k g)
    (both : ∀ g, Signs n g → Vanishes n k g → ¬EitherSign n g) :
    ∃ r, k ≤ r ∧ r < n ∧ Failure n r := by
  obtain ⟨f,s,o⟩ := hw
  obtain ⟨r,hr,hrn,ex⟩ := actual hn s o
  have below (l : ℕ) (hl : 0 < l) (g : Word) (sg : Signs l g) (og : Vanishes l r g) : n ≤ l :=
    le_of_not_gt (fun lt => short l hl lt g sg (og.lower hr))
  refine ⟨r,hr,hrn,lt_of_lt_of_le hk hr,least_pair ⟨hn,f,s,ex.1,fun _ => ex.2,by simp⟩ ?_,?_⟩
  · rintro l ⟨hl,g,sg,og,_⟩
    exact below l hl g sg og
  · rintro l ⟨hl,g,sg,og,ref⟩
    rcases (below l hl g sg og).eq_or_lt with rfl|lt
    · exact (both _ sg (og.lower hr) ref).elim
    · exact lt

theorem Failure.literal (h : Failure n r) :
    0 < r ∧ 0 < n ∧
    (∃ f, Signs n f ∧ (X-1)^r ∣ poly n f ∧ ¬(X-1)^(r+1) ∣ poly n f) ∧
    (∀ m, 0 < m → ∀ f, Signs m f → (X-1)^r ∣ poly m f →
      n ≤ m ∧ (EitherSign m f → n < m)) := by
  obtain ⟨hr,⟨⟨_,lo⟩,⟨⟨hn,f,s,o,top,_⟩,_⟩⟩,strict⟩ := h
  refine ⟨hr,hn,⟨f,s,exact_iff.mp ⟨o,top rfl⟩⟩,?_⟩
  intro m hm g sg og
  have vg := order_iff.mpr og
  exact ⟨lo _ ⟨hm,g,sg,vg,by simp,by simp⟩,fun e => strict _ ⟨hm,g,sg,vg,e⟩⟩

end Shortest
