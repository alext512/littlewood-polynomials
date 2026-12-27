import SignReserve.PinSearch

namespace SignReserve
open Finset

/-- A Boolean query on a rectangular integer system of equalities.
The variables indexed by B have bounds −1 and 1, all others are unrestricted. -/
abbrev Query := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ],
  Finset ι → (ι → κ → ℤ) → (κ → ℤ) → Bool

def ExactQuery (Q : Query) :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ),
    Q ι κ B A y = true ↔ ∃ z, Mixed B A y z

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  {B : Finset ι} {A : ι → κ → ℤ} {y : κ → ℤ} {p : Pins ι} {f : ι → ℝ}

def agrees (p : Pins ι) (z : ι → ℝ) :=
  ∀ t ∈ p, z t.1 = (t.2:ℝ)

theorem pin_row (A : ι → κ → ℤ) (p : Pins ι) (f : ι → ℝ) (j : Fin p.length) :
    productRow (pinRows A p) f (.inr j) = f (p.get j).1 := by
  simp [productRow,pinRows,mul_ite]

theorem agrees_iff : Mixed B (pinRows A p) (pinRhs y p) f ↔
    Mixed B A y f ∧ agrees p f := by
  constructor
  · intro h
    refine ⟨⟨h.1,fun j => h.2 (.inl j)⟩,fun t ht => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact (pin_row A p f j).symm.trans (h.2 (.inr j))
  · rintro ⟨h,e⟩
    refine ⟨h.1,?_⟩
    rintro (j | j)
    · exact h.2 j
    · exact (pin_row A p f j).trans (e _ (List.get_mem p j))

def MaxPins (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (p : Pins ι) :=
  (∃ f, Mixed B A y f ∧ agrees p f) ∧
  (∀ t ∈ p, if t.1 ∈ B then Bit (t.2) else t.2 = 0) ∧
  ∀ z, Mixed B A y z → agrees p z → ∀ i ∈ cold B z, ∃ t ∈ p, t.1 = i

theorem cold_value (h : Mixed B A y f) {i : ι} (hi : i ∈ cold B f) :
    ∃ k : ℤ, (if i ∈ B then Bit k else k = 0) ∧ f i = (k:ℝ) := by
  have off := (mem_sdiff.mp hi).2
  by_cases bi : i ∈ B
  · have nz : ¬|f i| < 1 := by simpa only [movable_iff,if_pos bi] using off
    have e := near_diff (h.1 i bi)
    rw [if_neg nz,abs_nonpos_iff,sub_eq_zero] at e
    exact ⟨_,by rw [if_pos bi]; exact near_bit (f i),e⟩
  · have e : f i = 0 := by simpa [movable_iff,bi] using off
    exact ⟨0,by simp [bi],by simpa using e⟩

variable [Fintype κ] [DecidableEq κ] {Q : Query} {keys : List ι}

def selectPins (Q : Query) (B : Finset ι) (A : ι → κ → ℤ) (y : κ → ℤ) (keys : List ι) :=
  takePins (fun p => Q ι _ B (pinRows A p) (pinRhs y p)) (trials B keys)

theorem select_maximal (q : ExactQuery Q) (feas : ∃ f, Mixed B A y f)
    (all : ∀ i, i ∈ keys) : MaxPins B A y (selectPins Q B A y keys) := by
  let ok (p : Pins ι) := Q ι _ B (pinRows A p) (pinRhs y p)
  let good (p : Pins ι) := ∃ f, Mixed B A y f ∧ agrees p f
  have iff (p : Pins ι) : ok p = true ↔ good p := by
    simp only [ok,q ι _,agrees_iff,good]
  have start : good [] := by
    obtain ⟨f,h⟩ := feas
    exact ⟨f,h,by simp [agrees]⟩
  have down (l u : Pins ι) (sub : ∀ t ∈ l, t ∈ u) (yes : good u) : good l := by
    obtain ⟨f,h,e⟩ := yes
    exact ⟨f,h,fun t ht => e t (sub _ ht)⟩
  obtain ⟨e,sub,maximal⟩ := take_spec iff start down (trials B keys)
  refine ⟨e,fun t ht => ((trial_mem _ _ _).mp (sub t ht)).2,?_⟩
  intro z h eq i hi
  obtain ⟨k,ad,ev⟩ := cold_value h hi
  refine ⟨(i,k),maximal _ ((trial_mem _ _ _).mpr ⟨all i,ad⟩) ⟨z,h,?_⟩,rfl⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact ev
  · exact eq t m

end SignReserve
