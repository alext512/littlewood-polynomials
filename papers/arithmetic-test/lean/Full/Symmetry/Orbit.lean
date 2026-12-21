import Obstruction.Obstruction

/-! Any realized profile at the bound gives all four, by reversing the
word and changing all signs. The transformations are invertible. -/

namespace Symmetry.Orbit
open Finset Obstruction Obstruction.Search

variable {n s k : ℕ} {u : Word} {S T : Choice}

def flip (r : Bool) (n i : ℕ) := if r then n-1-i else i

def move (r : Bool) (a : ℤ) (n : ℕ) (u : Word) (i : ℕ) :=
  a * u (flip r n i)

theorem flip_lt (r : Bool) {i : ℕ} (hi : i < n) : flip r n i < n := by
  unfold flip
  split <;> omega

theorem flip_twice (r : Bool) {i : ℕ} (hi : i < n) :
    flip r n (flip r n i) = i := by
  cases r <;> simp [flip]
  omega

theorem transitive : ∀ S ∈ candidates, ∀ T ∈ candidates,
    ∃ r : Bool, ∃ a ∈ ({1,-1} : Finset ℤ), ∀ j ∈ range 18,
      word T j = a * word S (flip r 18 j) := by
  decide +kernel

theorem move_signs (r : Bool) {a : ℤ} (ha : a ∈ ({1,-1} : Finset ℤ))
    (hu : Signs n u) : Signs n (move r a n u) := by
  intro i hi
  simp only [mem_insert, mem_singleton] at ha
  unfold move
  rcases ha with rfl | rfl <;> rcases hu _ (flip_lt r hi) with h | h <;> simp [h]

theorem affine (h : Order n u k) (c : ℤ) {t d : ℕ} (he : d+t < k) :
    ∑ i ∈ range n, u i * (i:ℤ)^d * (c-i)^t = 0 := by
  induction t generalizing d with
  | zero => simpa [moment] using h d (by omega)
  | succ t ih =>
    calc
      _ = (∑ i ∈ range n, u i * (i:ℤ)^d * (c-i)^t) * c -
          ∑ i ∈ range n, u i * (i:ℤ)^(d+1) * (c-i)^t := by
        rw [sum_mul, ← sum_sub_distrib]
        apply sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [ih (d := d) (by omega), ih (d := d+1) (by omega)]; ring

theorem move_order (r : Bool) (a : ℤ) (h : Order n u k) :
    Order n (move r a n u) k := by
  intro t ht
  unfold moment move
  simp only [mul_assoc, ← mul_sum]
  apply mul_eq_zero_of_right
  cases r with
  | false => exact h t ht
  | true =>
    have e : ∑ i ∈ range n, u i * ((n:ℤ)-1-i)^t = 0 := by
      simpa using affine h ((n:ℤ)-1) (d := 0) (t := t) (by omega)
    rw [← e]
    apply sum_bij (fun i _ => n-1-i)
    · intro i hi
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    · intro j hj
      have := mem_range.mp hj
      exact ⟨n-1-j,mem_range.mpr (by omega),by omega⟩
    · intro i hi
      have := mem_range.mp hi
      have id : (n:ℤ)-1-((n-1-i:ℕ):ℤ) = i := by omega
      simp [flip,id]

theorem flip_fiber (h : Layout n s) (r : Bool)
    {i j : ℕ} (hj : j < 18) (hi : i ∈ fiber 29 n (offset n+j)) :
    flip r n i ∈ fiber 29 n (offset n + flip r 18 j) := by
  cases r
  · exact hi
  · exact mirrored h hj i hi

theorem fiber_lt {i j : ℕ} (hi : i ∈ fiber 29 n j) : i < n :=
  mem_range.mp (mem_filter.mp hi).1

theorem move_signed (h : Layout n s) (r : Bool) (a : ℤ)
    (u : Word) {j : ℕ} (hj : j < 18) :
    signed 29 n (move r a n u) (offset n+j) =
      a * signed 29 n u (offset n + flip r 18 j) := by
  rw [signed,signed,mul_sum]
  apply sum_bij (fun i _ => flip r n i)
  · exact fun _ hi => flip_fiber h r hj hi
  · intro i hi l hl e
    have eq := congrArg (flip r n) e
    rw [flip_twice r (fiber_lt hi),flip_twice r (fiber_lt hl)] at eq
    exact eq
  · intro l hl
    have le := flip_fiber h r (flip_lt r hj) hl
    rw [flip_twice r hj] at le
    exact ⟨_, le, flip_twice r (fiber_lt hl)⟩
  · exact fun _ _ => rfl

theorem read_entry (hr : Reads 29 n s u (vector n S)) {j : ℕ} (hj : j < 18) :
    signed 29 n u (offset n+j) = (29:ℤ)^s * word S j := by
  rw [hr _ (slot _ hj)]
  exact congrArg (fun z : ℤ => (29:ℤ)^s * z) (fill_read n (word S) hj)

theorem identify : ∀ S ∈ candidates, ∀ T ∈ candidates,
    (∀ i ∈ range 18, word S i = word T i) → S = T := by
  decide +kernel

/-- A fixed invertible operation works for every word with the same profile. -/
theorem transport (h : Layout n s) (hS : S ∈ candidates) (hT : T ∈ candidates) :
    ∃ r : Bool, ∃ a ∈ ({1,-1} : Finset ℤ), ∀ u : Word,
      Signs n u → Order n u (28*s+4) → Reads 29 n s u (vector n S) →
      Reads 29 n s (move r a n u) (vector n T) := by
  obtain ⟨r,a,ha,e⟩ := transitive S hS T hT
  refine ⟨r,a,ha,?_⟩
  intro u hu ho hr
  obtain ⟨U,⟨hU,d⟩,_⟩ := read_unique h (move_signs r ha hu) (move_order r a ho)
  have he : U = T := by
    apply identify U hU T hT
    intro i hi
    have hi' := mem_range.mp hi
    apply mul_left_cancel₀ (by positivity : (29:ℤ)^s ≠ 0)
    rw [← read_entry d hi', move_signed h r a u hi', read_entry hr (flip_lt r hi'),
      e i hi, mul_left_comm]
  exact he ▸ d

theorem all_profiles (h : Layout n s) (hw : Attainable n (28*s+4)) :
    ∀ T ∈ candidates, ∃ u, Signs n u ∧ Exact n u (28*s+4) ∧ ¬Symmetric n u ∧
      Reads 29 n s u (vector n T) := by
  rintro T hT
  obtain ⟨u,hu,ho⟩ := hw
  obtain ⟨S,⟨hS,hr⟩,_⟩ := read_unique h hu ho
  obtain ⟨r,a,ha,ht⟩ := transport h hS hT
  have hw := move_signs r ha hu
  have hm := at_bound h hw (move_order r a ho)
  exact ⟨_,hw,hm.1,hm.2.1,ht u hu ho hr⟩

end Symmetry.Orbit
