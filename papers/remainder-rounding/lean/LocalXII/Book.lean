import LocalXII.ShortChange
import LocalXII.Extension

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Schedule
open SignReserve
variable {n d s j D : ℕ} {m g b : ℕ → ℕ} {mode : Option ℤ} {U J H L P G : ℤ[X]} {A B W : ℝ[X]} {bad : Option ℂ}

/-- Stored in reverse chronological order. g is read only at 1 through D. -/
structure Entry where
  s : ℕ
  g : ℕ → ℕ
  A : ℝ[X]
  U : ℤ[X]
  V : ℤ[X]

abbrev Book := List Entry

def Entry.inc (e : Entry) (D : ℕ) := changeZ e.s D e.g e.U e.V
def Entry.diff (e : Entry) (D n : ℕ) := changeR e.s D n e.g e.A e.U e.V

def zSum (n D : ℕ) (mode : Option ℤ) : Book → ℤ[X]
  | [] => 0
  | e::l => zSum n D mode l + mix n (e.inc D) mode

def rSum (n D : ℕ) (mode : Option ℤ) : Book → ℝ[X]
  | [] => 0
  | e::l => rSum n D mode l + mix n (e.diff D n) mode

def storedZ (P H : ℤ[X]) (n D : ℕ) (mode : Option ℤ) (l : Book) :=
  H + (zSum n D mode l)%ₘ P

def storedR (P : ℤ[X]) (W : ℝ[X]) (n D : ℕ) (mode : Option ℤ) (l : Book) :=
  W + (rSum n D mode l)%ₘ P.map toReal

inductive Record (n D : ℕ) (mode : Option ℤ) (m : ℕ → ℕ)
    (P T : ℤ[X]) (E : ℝ[X]) : (ℕ → ℕ) → Book → Prop
  | nil {g : ℕ → ℕ} : (∀ t ∈ Icc 1 D, ¬m t < g t) → Record n D mode m P T E g []
  | next {g : ℕ → ℕ} {s : ℕ} {l : Book} {U V : ℤ[X]}
      (step : Finish m g D s)
      (prior : Record n D mode m P T E (before g s) l)
      (round : Rounding s D (before g s)
        (gap mode (storedZ P T n D mode l) (storedR P E n D mode l))
        (avoid s (m 1) (storedZ P T n D mode l) mode) U V) :
      Record n D mode m P T E g
        (⟨s,g,gap mode (storedZ P T n D mode l) (storedR P E n D mode l),U,V⟩ :: l)

theorem record_exists (n D : ℕ) (mode : Option ℤ) (m g : ℕ → ℕ) (P T : ℤ[X]) (E : ℝ[X]) :
    ∃ l, Record n D mode m P T E g l := by
  by_cases need : ∃ t ∈ Icc 1 D, m t < g t
  · obtain ⟨s,e⟩ := finish_exists need
    obtain ⟨l,h⟩ := record_exists n D mode m (before g s) P T E
    obtain ⟨U,V,p⟩ := rounds e.mem (before g s)
      (gap mode (storedZ P T n D mode l) (storedR P E n D mode l))
      (avoid s (m 1) (storedZ P T n D mode l) mode)
    exact ⟨_,Record.next e h p⟩
  · exact ⟨[],Record.nil (fun t ht hh => need ⟨t,ht,hh⟩)⟩
termination_by (layers D g).natDegree
decreasing_by exact e.shrink

theorem Record.steps {l : Book} (p : Record n D mode m P H W g l) :
    l.length ≤ (layers D g).natDegree := by
  induction p with
  | nil => simp
  | next e _ _ ih => exact Nat.succ_le_of_lt (ih.trans_lt e.shrink)

theorem storedZ_eq (_hp : P.Monic) (H : ℤ[X]) (l : Book) :
    storedZ P (H%ₘ P) n D mode l = (H+zSum n D mode l)%ₘ P :=
  (add_modByMonic _ _).symm

theorem storedR_eq (_hp : P.Monic) (W : ℝ[X]) (l : Book) :
    storedR P (W%ₘ P.map toReal) n D mode l = (W+rSum n D mode l)%ₘ P.map toReal :=
  (add_modByMonic _ _).symm

end Schedule

end
end LocalXII
