import SignReserve.Lift

namespace SignReserve
open Finset
variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {p e f : ℕ → ℤ}
    {a : ZV r}

/-- Signs of a sparse point of a rational box program. -/
abbrev OuterFn (r : ℕ) := (ℕ → ZV r) → Finset ℕ → ZV r → ℕ → ℤ

def IsOuter (E : OuterFn r) := ∀ (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r),
  Box V S 1 (toR x) → ∃ z : ℕ → ℝ, (∀ i ∈ S, |z i| ≤ 1) ∧
    ∑ i ∈ S, z i • realCol V i = toR x ∧ (interior S z).card ≤ r ∧
    (∀ i ∈ S, E V S x i = near (z i))

theorem outer_exists (r : ℕ) : ∃ E : OuterFn r, IsOuter E := by
  classical
  let E (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r) :=
    if e : Box V S 1 (toR x) then fun i => near (e.sparse.choose i) else fun _ => 1
  refine ⟨E,fun V S x e => ?_⟩
  obtain ⟨cap,eq,few⟩ := e.sparse.choose_spec
  exact ⟨_,cap,eq,few,fun i _ => by simp only [E,dif_pos e]⟩

def net (V : ℕ → ZV r) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r) :=
  a - ∑ i ∈ B, p i • V i

def half (x : ZV r) : ZV r := fun j => x j / 2

theorem half_spec {x y : ZV r} (eq : x = (2:ℤ) • y) : half x = y := by
  ext i
  rw [half,eq,Pi.smul_apply,smul_eq_mul]
  omega

def fill (B S : Finset ℕ) (p e f : ℕ → ℤ) (i : ℕ) :=
  if i ∈ B then p i else if i ∈ S then f i else e i

def Output (V : ℕ → ZV r) (n : ℕ) (B : Finset ℕ) (p : ℕ → ℤ) (a : ZV r)
    (w : ℕ → ℤ) := (∀ i ∈ range n, Bit (w i)) ∧ (∀ i ∈ B, w i = p i) ∧
       ∑ i ∈ range n, w i • V i = a

theorem fill_ok (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (he : ∀ i ∈ range n \ (S ∪ B), Bit (e i))
    (hf : ∀ i ∈ S, Bit (f i))
    (eq : ∑ i ∈ S, f i • V i = net V (range n \ (S ∪ B)) e (net V B p a)) :
    Output V n B p a (fill B S p e f) ∧
      ∀ i ∈ range n \ (S ∪ B), fill B S p e f i = e i := by
  have prescribed (i) (hi : i ∈ B) : fill B S p e f i = p i := if_pos hi
  have reserve (i) (hi : i ∈ S) : fill B S p e f i = f i := by
    have no : i ∉ B := fun z => disjoint_left.mp dis hi z
    simp [fill,no,hi]
  have exterior (i) (hi : i ∈ range n \ (S ∪ B)) : fill B S p e f i = e i := by
    have ⟨a,b⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hi).2)
    simp [fill,a,b]
  refine ⟨⟨fun i hi => ?_,prescribed,?_⟩,exterior⟩
  · by_cases bi : i ∈ B
    · rw [prescribed i bi]; exact bits i bi
    by_cases si : i ∈ S
    · rw [reserve i si]; exact hf i si
    have ei : i ∈ range n \ (S ∪ B) := by simp [hi,si,bi]
    rw [exterior i ei]
    exact he i ei
  · rw [← sum_sdiff (union_subset ss bs),sum_union dis]
    rw [sum_congr (s₁:=range n \ (S ∪ B)) rfl (fun i hi =>
      congrArg (fun z : ℤ => z • V i) (exterior i hi)),sum_congr (s₁:=S) rfl (fun i hi =>
      congrArg (fun z : ℤ => z • V i) (reserve i hi)),sum_congr (s₁:=B) rfl (fun i hi =>
      congrArg (fun z : ℤ => z • V i) (prescribed i hi)),eq]
    unfold net
    abel

end SignReserve
