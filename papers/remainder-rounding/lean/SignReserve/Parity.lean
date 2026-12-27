import SignReserve.Stride
import Mathlib.Tactic.Abel

namespace SignReserve
open Finset
noncomputable section

variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {a x y : ZV r} {p : ℕ → ℤ}

/-- Coordinatewise parity on exactly the original n sites. -/
def OddOn (V : ℕ → ZV r) (n : ℕ) (a : ZV r) :=
  ∀ j, (2:ℤ) ∣ a j - ∑ i ∈ range n, V i j

theorem OddOn.twice (h : OddOn V n a) : ∃ v, a - ∑ i ∈ range n, V i = (2:ℤ) • v := by
  choose v hv using h
  exact ⟨v,funext fun j => by simpa only [Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul] using hv j⟩

theorem SignedOn.odd (s : SignedOn V (range n) a) : OddOn V n a := by
  obtain ⟨f,bit,rfl⟩ := s
  intro j
  rw [sum_apply,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [Pi.smul_apply,smul_eq_mul]
  rcases bit i hi with eq|eq <;> rw [eq] <;> omega

theorem OddOn.difference (h : OddOn V n a) (s : SignedOn V (range n) x) :
    ∃ v, a - x = (2:ℤ) • v := by
  obtain ⟨u,eu⟩ := h.twice
  obtain ⟨v,ev⟩ := s.odd.twice
  exact ⟨u-v,by rw [smul_sub,←eu,←ev]; abel⟩

/-- A witness on all sites that remembers the prescribed values, not just their sum. -/
def Realizes (V : ℕ → ZV r) (n : ℕ) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r) :=
  ∃ f : ℕ → ℤ, (∀ i ∈ range n, Bit (f i)) ∧ (∀ i ∈ B, f i = p i) ∧
    ∑ i ∈ range n, f i • V i = a

theorem Realizes.signed (h : Realizes V n B p a) : SignedOn V (range n) a := by
  obtain ⟨f,b,_,e⟩ := h
  exact ⟨f,b,e⟩

def Keeps (V : ℕ → ZV r) (n : ℕ) (B S : Finset ℕ) (p e : ℕ → ℤ) (a : ZV r) :=
  ∃ f : ℕ → ℤ, (∀ i ∈ range n, Bit (f i)) ∧ (∀ i ∈ B, f i = p i) ∧
    (∀ i ∈ range n \ (S ∪ B), f i = e i) ∧ ∑ i ∈ range n, f i • V i = a

theorem Keeps.realizes {e : ℕ → ℤ} (h : Keeps V n B S p e a) : Realizes V n B p a := by
  obtain ⟨f,b,fr,_,eq⟩ := h
  exact ⟨f,b,fr,eq⟩

theorem assemble (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) {e : ℕ → ℤ} (he : ∀ i ∈ range n \ (S ∪ B), Bit (e i))
    (inner : SignedOn V S y) :
    Keeps V n B S p e ((∑ i ∈ range n \ (S ∪ B), e i • V i) + (y + ∑ i ∈ B, p i • V i)) := by
  obtain ⟨s,hs,rfl⟩ := inner
  let f (i : ℕ) := if i ∈ B then p i else if i ∈ S then s i else e i
  have prescribed (i) (hi : i ∈ B) : f i = p i := if_pos hi
  have reserve (i) (hi : i ∈ S) : f i = s i := by
    have no : i ∉ B := fun z => disjoint_left.mp dis hi z
    simp [f,no,hi]
  have exterior (i) (hi : i ∈ range n \ (S ∪ B)) : f i = e i := by
    have ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hi).2)
    simp [f,a,b]
  refine ⟨f,fun i hi => ?_,prescribed,exterior,?_⟩
  · by_cases bi : i ∈ B
    · rw [prescribed i bi]; exact bits i bi
    by_cases si : i ∈ S
    · rw [reserve i si]; exact hs i si
    have ei : i ∈ range n \ (S ∪ B) := by simp [hi,si,bi]
    rw [exterior i ei]
    exact he i ei
  · rw [← sum_sdiff (union_subset ss bs),sum_union dis]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [exterior i hi]) ?_
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [reserve i hi])
      (sum_congr rfl fun i hi => by rw [prescribed i hi])

end
end SignReserve
