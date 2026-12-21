import Arithmetic.Representatives

/-! A finite search that tries zero first and constructs only the current
coefficient vector. It also covers the sole function on an empty index set. -/
namespace Arithmetic.Machine
open Finset Polynomial

def scan (q : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => q i || scan q i

def axis (b : ℕ) (f : Fin (2*b+1) → Bool) : Bool :=
  scan (fun i => f ⟨min b i,by omega⟩ || f ⟨2*b-min b i,by omega⟩) (b+1)

def search (b : ℕ) : (t : ℕ) → (Digits t b → Bool) → Bool
  | 0, f => f Fin.elim0
  | t+1, f => axis b fun a => search b t fun u => f (Fin.cons a u)

theorem scan_iff (q : ℕ → Bool) (n : ℕ) :
    scan q n = true ↔ ∃ i < n, q i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨i,by omega,h⟩
    rintro ⟨i,hi,h⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|he
    · exact .inl h
    · exact .inr ⟨i,he,h⟩

theorem axis_iff (b : ℕ) (f : Fin (2*b+1) → Bool) :
    axis b f = true ↔ ∃ a, f a = true := by
  simp only [axis,scan_iff,Bool.or_eq_true]
  constructor
  · rintro ⟨i,hi,h|h⟩ <;> exact ⟨_,h⟩
  rintro ⟨a,ha⟩
  by_cases hh : a.val ≤ b
  · refine ⟨a.val,by omega,.inl ?_⟩
    exact (congrArg f (show (⟨min b a.val,by omega⟩ : Fin (2*b+1)) = a from
      Fin.ext (min_eq_right hh))).trans ha
  refine ⟨2*b-a.val,by omega,.inr ?_⟩
  exact (congrArg f (show (⟨2*b-min b (2*b-a.val),by omega⟩ : Fin (2*b+1)) = a from
    Fin.ext (by dsimp; omega))).trans ha

theorem search_iff (b t : ℕ) (f : Digits t b → Bool) :
    search b t f = true ↔ ∃ u, f u = true := by
  induction t with
  | zero =>
    rw [search]
    exact ⟨fun h => ⟨_,h⟩,fun ⟨u,hu⟩ =>
      (congrArg f (show Fin.elim0 = u from funext (fun i => Fin.elim0 i))).trans hu⟩
  | succ t ih =>
    simp only [search,axis_iff,ih]
    constructor
    · rintro ⟨a,u,h⟩
      exact ⟨_,h⟩
    rintro ⟨u,hu⟩
    exact ⟨u 0,Fin.tail u,by rw [Fin.cons_self_tail,hu]⟩

end Arithmetic.Machine
