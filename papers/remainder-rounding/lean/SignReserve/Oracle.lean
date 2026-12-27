import SignReserve.SmallOuter
import SignReserve.SmallInner
import SignReserve.Run

namespace SignReserve
open Finset
noncomputable section

/-- All constraints on a solver answer pertain to one feasible point.
Both solvers can keep a common rational denominator of bounded height. -/
def ShortOuter {r : ℕ} (E : OuterFn r) :=
  ∀ (V : ℕ → ZV r) (S : Finset ℕ) (x : ZV r), Box V S 1 (toR x) →
    ∃ z : ℕ → ℝ, (∀ i ∈ S, |z i| ≤ 1) ∧ ∑ i ∈ S, z i • realCol V i = toR x ∧
      (interior S z).card ≤ r ∧ (∀ i ∈ S, E V S x i = near (z i)) ∧
      ∀ b : ℕ, (∀ i ∈ S, ∀ j, |V i j| ≤ 2^b) → (∀ j, |x j| ≤ 2^b) →
      Short (pointBits S.card r b) (fun i : ↥S => z i)

def ShortFloor {m : ℕ} {ι : Type} [Fintype ι] (P : FloorFn m ι) :=
  ∀ (A : ι → ZV m) (y : ZV m) (b : ℕ), (∃ x, stripPoint A y b x) →
    ∃ x, stripPoint A y b x ∧ (∀ i, P A y b i = ⌊x i⌋) ∧
      ∀ k : ℕ, (∀ i j, |A i j| ≤ 2^k) → (∀ j, |y j| ≤ 2^k) → (b:ℤ) ≤ 2^k →
      Short (pointBits (Fintype.card ι + m) m k) x

variable {m r : ℕ} {ι : Type} [Fintype ι]

theorem ShortOuter.valid {E : OuterFn r} (h : ShortOuter E) : IsOuter E := by
  intro V S x box
  obtain ⟨z,a,b,c,d,_⟩ := h V S x box
  exact ⟨z,a,b,c,d⟩

theorem ShortFloor.valid {P : FloorFn m ι} (h : ShortFloor P) : IsFloor P := by
  intro A y b ex
  obtain ⟨z,a,c,_⟩ := h A y b ex
  exact ⟨z,a,c⟩

theorem short_outer_exists (r : ℕ) : ∃ E : OuterFn r, ShortOuter E := by
  classical
  let E (V : ℕ → ZV r) (S : Finset ℕ) (a : ZV r) :=
    if e : Box V S 1 (toR a) then fun i => near ((small_outer e).choose i) else fun _ => 1
  refine ⟨E,fun V S a box => ?_⟩
  obtain ⟨cap,eq,few,sm⟩ := (small_outer box).choose_spec
  exact ⟨_,cap,eq,few,fun i _ => by simp only [E,dif_pos box],sm⟩

theorem short_floor_exists (m : ℕ) (ι : Type) [Fintype ι] :
    ∃ P : FloorFn m ι, ShortFloor P := by
  classical
  let P (A : ι → ZV m) (y : ZV m) (b : ℕ) :=
    if e : ∃ x, stripPoint A y b x then fun i => ⌊(small_inner e).choose i⌋ else 0
  refine ⟨P,fun A y b ex => ?_⟩
  obtain ⟨ok,sm⟩ := (small_inner ex).choose_spec
  exact ⟨_,ok,fun i => by simp only [P,dif_pos ex],sm⟩

theorem primitives (r d q n : ℕ) :
    ∃ (D : DetFn r) (P : InnerFn d q n) (E : OuterFn r),
      IsDet D ∧ ShortFloor P ∧ ShortOuter E := by
  obtain ⟨E,he⟩ := short_outer_exists r
  obtain ⟨P,hp⟩ := short_floor_exists (width d q n) (Stencil d (width d q n))
  exact ⟨fun U => (Matrix.of U).det,P,E,fun _ => rfl,hp,he⟩

omit [Fintype ι] in
theorem Short.rational {x : ι → ℝ} {k : ℕ} (short : Short k x) :
    ∃ (d : ℤ) (v : ι → ℤ), d ≠ 0 ∧ |d| ≤ 2^k ∧ ∀ i, |v i| ≤ 2^k ∧
      ((((v i:ℚ)/d):ℚ):ℝ) = x i := by
  obtain ⟨d,nz,cap,w⟩ := short
  choose v small eq using w
  refine ⟨d,v,nz,cap,fun i => ⟨small i,?_⟩⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,div_eq_iff (by exact_mod_cast nz),eq]

end
end SignReserve
