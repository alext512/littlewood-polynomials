import Sw.Enumerated

open Finset Block14
namespace Grid31

/-- The order s=0 is an unused sentinel in the printed table. -/
def Rating (w C : ℕ) (σ : ℤ) (score : ℕ) :=
  ∀ s, 0 < s → s ≤ 30 → (Possible w C s σ ↔ s ≤ score)

structure Ratings (w C g a p : ℕ) : Prop where
  ordinary : Rating w C 0 g
  negative : Rating w C (-1) a
  positive : Rating w C 1 p

variable {w C d s t : ℕ} {σ : ℤ}

theorem Possible.lower (m : Possible w C s σ) (h : t ≤ s) : Possible w C t σ := by
  obtain ⟨z,e,hz⟩ := m
  exact ⟨z,⟨e.pos,fun i hi => e.low i (hi.trans_le h),e.law⟩,hz⟩

theorem Possible.ordinary (m : Possible w C s σ) : Possible w C s 0 := by
  obtain ⟨z,e,hz⟩ := m
  exact ⟨z,⟨e.pos,e.low,.inl rfl⟩,hz⟩

theorem Rated (v : 0 < d → Possible w C d σ) (o : d < 30 → ¬Possible w C (d+1) σ) :
    Rating w C σ d := by
  intro t ht le
  refine ⟨fun p => ?_,fun td => (v (by omega)).lower td⟩
  by_contra h
  exact o (by omega) (p.lower (by omega))

theorem deny (x : ¬Possible w C s 0) : ¬Possible w C s σ := fun p => x p.ordinary

def residue (h : ℕ) := 14*h%62
def width (h : ℕ) := min (residue h) (62-residue h)
def offset (h : ℕ) := residue h - 31
def cap (h : ℕ) := min 31 (134980*h/100000)

def anyRate (h : ℕ) := if h ≤ 22 then nth [3,6,14,16,18,18,22,21,23,23,22,24,25,26,26,27,30,28,30,27,30,30] (h-1) else 30
def antiRate (h : ℕ) := if h ≤ 22 then nth [3,5,13,15,17,17,19,21,23,21,21,23,25,25,25,27,29,27,29,27,29,29] (h-1) else 30
def palRate (h : ℕ) := if h ≤ 22 then nth [0,6,12,16,18,18,22,20,22,22,22,24,24,26,26,26,30,28,30,26,30,30] (h-1) else 30
def GridLine (h : ℕ) := Ratings (width h) (cap h) (anyRate h) (antiRate h) (palRate h)

end Grid31
