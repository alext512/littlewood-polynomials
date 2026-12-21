import Margin.Grid

noncomputable section

open Finset

namespace Margin

/-- The arithmetic assumptions for one block, order and reflection flag.
Padding is required only when both lengths belong to the same block. -/
structure Rules (X L W : ℕ) (T : ℝ) (outer inner : ℕ → Prop) : Prop where
  positive : 0 < X
  divisor : 0 < L
  period : 0 < W
  divides : L ∣ W
  threshold : 0 ≤ T
  necessary : ∀ n, X ≤ n → n < 2*X → outer n → L ∣ n
  padding : ∀ n b : ℕ, X ≤ n → n+2*b < 2*X → outer n →
    0 < b → W ∣ b → T ≤ (b : ℝ) → inner (n+2*b)

/-- A finite family of unresolved lengths. A subset of the entire gap suffices. -/
def Unresolved (X : ℕ) (outer inner : ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ n ∈ s, X ≤ n ∧ n < 2*X ∧ outer n ∧ ¬inner n

def jump (W : ℕ) (T : ℝ) : ℕ := ⌊T / (W : ℝ)⌋₊ + 1
def modulus (L W : ℕ) (T : ℝ) : ℕ := 2 * (W / L) * jump W T

variable {X L W : ℕ} {T : ℝ} {outer inner : ℕ → Prop} {s : Finset ℕ}

theorem jump_pos (W : ℕ) (T : ℝ) : 0 < jump W T := Nat.succ_pos _

theorem jump_bounds (hw : 0 < W) (ht : 0 ≤ T) :
    T < (W : ℝ) * (jump W T : ℝ) ∧ (W : ℝ) * (jump W T : ℝ) ≤ W + T := by
  have hp : (0 : ℝ) < W := by exact_mod_cast hw
  have hl := (div_lt_iff₀' hp).mp (Nat.lt_floor_add_one (T / (W : ℝ)))
  have hu := (le_div_iff₀' hp).mp (Nat.floor_le (div_nonneg ht hp.le))
  rw [jump, Nat.cast_add, Nat.cast_one]
  exact ⟨hl, by linarith only [hu]⟩

theorem Rules.mod_pos (h : Rules X L W T outer inner) : 0 < modulus L W T := by
  have hq := Nat.div_pos (Nat.le_of_dvd h.period h.divides) h.divisor
  exact Nat.mul_pos (Nat.mul_pos (by decide) hq) (jump_pos W T)

theorem Rules.mod_mul (h : Rules X L W T outer inner) :
    L * modulus L W T = 2 * (W * jump W T) := by
  calc
    _ = 2 * ((L * (W/L)) * jump W T) := by unfold modulus; ring
    _ = _ := by rw [Nat.mul_div_cancel' h.divides]

theorem Rules.recover (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s)
    {n : ℕ} (hn : n ∈ s) : L * (n/L) = n :=
  Nat.mul_div_cancel' (h.necessary n (hs n hn).1 (hs n hn).2.1 (hs n hn).2.2.1)

/-- A collision modulo the enlarged period creates a permitted padding step. -/
theorem Rules.forbid (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s)
    {n m : ℕ} (hn : n ∈ s) (hm : m ∈ s) (lt : n < m)
    (collision : n/L ≡ m/L [MOD modulus L W T]) : False := by
  have hd := (Nat.modEq_iff_dvd' (Nat.div_le_div_right lt.le)).mp collision
  obtain ⟨k, hk⟩ := hd
  have gap : m - n = 2 * (W * (jump W T * k)) := by
    calc
      _ = L * (m/L - n/L) := by
        rw [Nat.mul_sub_left_distrib, h.recover hs hm, h.recover hs hn]
      _ = _ := by rw [hk, ← mul_assoc, h.mod_mul]; ring
  have kp : 0 < k := by
    by_contra hn'
    have hz : k = 0 := by omega
    rw [hz, mul_zero, mul_zero, mul_zero] at gap
    omega
  let b := W * (jump W T * k)
  have bd : n + 2*b = m := by dsimp [b]; omega
  have bp : 0 < b := Nat.mul_pos h.period (Nat.mul_pos (jump_pos W T) kp)
  have he : T ≤ (b : ℝ) := by
    have le : W * jump W T ≤ b := by
      unfold b
      rw [← mul_assoc]
      exact Nat.le_mul_of_pos_right _ kp
    exact (jump_bounds h.period h.threshold).1.le.trans (by exact_mod_cast le)
  obtain ⟨hn1, _, hno, _⟩ := hs n hn
  obtain ⟨_, hm2, _, hmi⟩ := hs m hm
  have hi := h.padding n b hn1 (by rwa [bd]) hno bp (Nat.dvd_mul_right W _) he
  exact hmi (bd ▸ hi)

theorem Rules.inject (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s) :
    Set.InjOn (fun n => (n/L) % modulus L W T) (s : Set ℕ) := by
  intro n hn m hm he
  rcases lt_trichotomy n m with lt | eq | gt
  · exact (h.forbid hs hn hm lt he).elim
  · exact eq
  · exact (h.forbid hs hm hn gt he.symm).elim

theorem Rules.count (h : Rules X L W T outer inner) (hs : Unresolved X outer inner s) :
    s.card ≤ modulus L W T := by
  simpa only [card_range] using
    (card_le_card_of_injOn (s := s) (t := range (modulus L W T))
      (fun n => (n/L) % modulus L W T) (fun n _ => mem_range.mpr (Nat.mod_lt _ h.mod_pos))
      (h.inject hs))

end Margin
