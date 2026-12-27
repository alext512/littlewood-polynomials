import LocalXII.Book
import LocalXII.DivideD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve Schedule Compression
open scoped Classical
variable {P H L G T : ℤ[X]} {A B E : ℝ[X]} {n d D m' r s k : ℕ} {mode : Option ℤ}
  {m g : ℕ → ℕ} {bad : Option ℂ}

def select (D : ℕ) (m g : ℕ → ℕ) :=
  let R := Icc 1 D
  (R.filter fun s => bump m g s = R.sup (bump m g)).sup id

theorem select_eq (h : Finish m g D s) : select D m g = s := by
  have eq : bump m g s = (Icc 1 D).sup (bump m g) :=
    le_antisymm (le_sup (f := bump m g) h.mem) (Finset.sup_le h.peak)
  exact le_antisymm (Finset.sup_le fun t ht => h.tie t (mem_filter.mp ht).1
      ((mem_filter.mp ht).2.trans eq.symm))
    (le_sup (f := id) (mem_filter.mpr ⟨h.mem,eq⟩))

theorem select_spec (need : ∃ t ∈ Icc 1 D, m t < g t) :
    Finish m g D (select D m g) := by
  obtain ⟨s,e⟩ := finish_exists need
  rw [select_eq e]
  exact e

def step (D s : ℕ) (mode : Option ℤ) (m g : ℕ → ℕ) (H : ℤ[X]) (W : ℝ[X]) : Entry :=
  let A := gap mode H W
  let b := before g s
  ⟨s,g,A,target s D b A (avoid s (m 1) H mode),ticketOf s D b⟩

def expand (P T : ℤ[X]) (E : ℝ[X]) (D n : ℕ) (mode : Option ℤ)
    (m : ℕ → ℕ) : ℕ → (ℕ → ℕ) → Book
  | 0, _ => []
  | r+1, g =>
    if ∃ t ∈ Icc 1 D, m t < g t then
      let s := select D m g
      let l := expand P T E D n mode m r (before g s)
      step D s mode m g (storedZ P T n D mode l) (storedR P E n D mode l) :: l
    else []

theorem expand_valid (T : ℤ[X]) (E : ℝ[X]) (mode : Option ℤ) (m : ℕ → ℕ)
    (enough : (layers D g).natDegree ≤ r) :
    Record n D mode m P T E g (expand P T E D n mode m r g) := by
  induction r generalizing g with
  | zero =>
    rw [expand]
    refine Record.nil fun i hi e => ?_
    have h := (select_spec (m:=m) (g:=g) (D:=D) ⟨i,hi,e⟩).shrink
    omega
  | succ r ih =>
    rw [expand]
    split
    next need =>
      have h := select_spec need
      have sl := h.shrink
      exact Record.next h (ih (g:=before g (select D m g)) (by omega)) (target_spec h.mem _ _ _)
    next empty => exact Record.nil (fun i hi e => empty ⟨i,hi,e⟩)

end Direct

end
end LocalXII
