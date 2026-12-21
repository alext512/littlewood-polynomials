import Block14.Balance
import Block14.Exclude

namespace Block14

theorem no_reflection {z : Word} (h : Pass 20 4 z) : ¬ EitherSign 20 z :=
  fun s => s.elim (no_plus h) (no_minus h.1)

/-- The requested s=14 row, on arbitrary integral blocks.
The three displayed witnesses are fixed functions on the 31 sites. -/
theorem decisive :
    (∀ z, ¬ Pass 14 1 z) ∧ (∀ z, ¬ Pass 28 2 z) ∧
    (∀ z, Pass 20 4 z → ¬ EitherSign 20 z) ∧
    Pass 20 4 seed ∧ ¬ EitherSign 20 seed ∧
    (Pass 6 5 plus ∧ Reflects 6 1 plus) ∧
    (Pass 6 5 minus ∧ Reflects 6 (-1) minus) :=
  ⟨fun z h => one z h.1,fun z h => two z h.1,fun _ => no_reflection,three,
    no_reflection three,four_plus,four_minus⟩

/-- The rotation data take R=14h mod 62 as given. -/
def width (h : ℕ) := min (14*h%62) (62-14*h%62)

def Feasible (C : ℕ → ℕ) (Q : ℕ → Word → Prop) (h : ℕ) :=
  0 < h ∧ ∃ z, Pass (width h) (C h) z ∧ Q (width h) z

def First (P : ℕ → Prop) (k : ℕ) := P k ∧ ∀ h, P h → k ≤ h

theorem first_ordinary {C : ℕ → ℕ} (a : C 1 = 1) (b : C 2 = 2) (c : C 3 = 4) :
    First (Feasible C (fun _ _ => True)) 3 := by
  constructor
  · exact ⟨by decide,seed,by rw [c]; exact three,trivial⟩
  rintro h ⟨pos,z,hits,_⟩
  by_contra! lt
  rcases (show h = 1 ∨ h = 2 by omega) with rfl|rfl
  · rw [a] at hits
    exact one z hits.1
  · rw [b] at hits
    exact two z hits.1

theorem first_reflected {C : ℕ → ℕ} (a : C 1 = 1) (b : C 2 = 2)
    (c : C 3 = 4) (d : C 4 = 5)
    (Q : ℕ → Word → Prop) (implies : ∀ w z, Q w z → EitherSign w z)
    (ok : Q 6 plus ∨ Q 6 minus) :
    First (Feasible C Q) 4 := by
  constructor
  · rcases ok with yes|yes
    · exact ⟨by decide,plus,by rw [d]; exact four_plus.1,yes⟩
    · exact ⟨by decide,minus,by rw [d]; exact four_minus.1,yes⟩
  rintro h ⟨pos,z,hits,okQ⟩
  have min3 := (first_ordinary a b c).2 h ⟨pos,z,hits,trivial⟩
  by_contra! lt
  have hh : h = 3 := by omega
  subst h
  rw [c] at hits
  exact no_reflection hits (implies _ z okQ)

/-- No condition on the cap at any larger multiplier is used. -/
theorem minima {C : ℕ → ℕ} (a : C 1 = 1) (b : C 2 = 2) (c : C 3 = 4) (d : C 4 = 5) :
    First (Feasible C (fun _ _ => True)) 3 ∧
    First (Feasible C EitherSign) 4 ∧
    First (Feasible C (fun w => Reflects w 1)) 4 ∧
    First (Feasible C (fun w => Reflects w (-1))) 4 :=
  ⟨first_ordinary a b c,
    first_reflected a b c d _ (fun _ _ e => e) (.inl (.inl four_plus.2)),
    first_reflected a b c d _ (fun _ _ e => .inl e) (.inl four_plus.2),
    first_reflected a b c d _ (fun _ _ e => .inr e) (.inr four_minus.2)⟩

end Block14
