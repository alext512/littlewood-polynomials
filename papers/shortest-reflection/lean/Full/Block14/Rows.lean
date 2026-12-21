import Block14.Model

open Finset
namespace Block14

def entries (l : List ℤ) : Word := fun i => l[i]?.getD 0

def positions (w C : ℕ) (z : Word) : Bool :=
  every (fun i => decide (-(C:ℤ) ≤ z i ∧ z i ≤ C ∧
    z i % 2 = if i < w then 1 else 0)) 31

def moments (z : Word) : Bool :=
  every (fun b => decide ((tot (fun i => (bin i b : ℤ)*z i) 31) % 31 = 0)) 14

def reversed (w : ℕ) (σ : ℤ) (z : Word) : Bool :=
  every (fun i => decide (z (mate w i) = σ * z i)) 31

variable {w C : ℕ} {σ : ℤ} {z : Word}

theorem checked (p : positions w C z = true) (m : moments z = true) :
    Modular w C z := by
  constructor
  · intro i hi
    obtain ⟨le,ge,r⟩ := of_decide_eq_true (every_eq p i hi)
    exact ⟨abs_le.mpr ⟨le,ge⟩,r⟩
  · intro b hb
    have q := of_decide_eq_true (every_eq m b hb)
    simp only [tot_eq,bin_eq] at q
    exact Int.dvd_iff_emod_eq_zero.mpr q

theorem checked_pass (p : positions w C z = true) (m : moments z = true)
    (s : tot z 31 = 0) : Pass w C z :=
  ⟨checked p m, by rwa [tot_eq] at s⟩

theorem checked_reflects (r : reversed w σ z = true) : Reflects w σ z :=
  fun i hi => of_decide_eq_true (every_eq r i hi)

theorem one (x : Word) : ¬ Modular 14 1 x := by
  intro h
  have eq : moment 13 x = x 13 := by
    unfold moment
    rw [sum_eq_single_of_mem 13 (by decide : 13 ∈ range 31)]
    · simp
    intro i hi ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · simp [Nat.choose_eq_zero_of_lt lt]
    · have a := (h.1 i (mem_range.mp hi))
      unfold Position at a
      rw [abs_le,if_neg (by omega)] at a
      rw [show x i = 0 by omega, mul_zero]
  have dvd := h.2 13 (by decide)
  rw [eq] at dvd
  have a := h.1 13 (by decide)
  unfold Position at a
  rw [abs_le,if_pos (by decide)] at a
  omega

end Block14
