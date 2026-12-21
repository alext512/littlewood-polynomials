import Sw.ShortBlock

namespace Shortest
open Reflection

structure Window (B : ℕ) : Prop where
  positive : 0 < B
  bound : 100*B ≤ 135*(923521*scale31)
  position : B%1847042 = 29791*14

def Required (B r : ℕ) : Prop :=
  ∀ n, 0 < n → n < 3*B → ∀ u, Signs n u → Vanishes n r u → B ∣ n

theorem scale_min : 4 ≤ scale31 := by
  have small (a : ℕ) (ha : 1 ≤ a) : 4 ≤ 31^a :=
    le_trans (show 4 ≤ 31^1 by decide) (Nat.pow_le_pow_right (by decide : 0 < 31) ha)
  unfold scale31
  apply small
  decide

variable {B N r : ℕ} {u : Word}

theorem Window.caps (h : Window B) : Cap B 1 ∧ Cap (2*B) 2 ∧ Cap (3*B) 4 := by
  have := h.bound
  have := scale_min
  unfold Cap
  omega

theorem Window.deny_B (h : Window B) (s : Signs B u) : ¬Vanishes B 1028812373984 u :=
  first_excluded h.caps.1 h.position s

theorem Window.deny_double (h : Window B) (s : Signs (2*B) u) :
    ¬Vanishes (2*B) 1028812373984 u :=
  second_excluded h.caps.2.1 (by have := h.position; omega) s

theorem Window.deny_reflection (h : Window B) (s : Signs (3*B) u)
    (o : Vanishes (3*B) 1028812373984 u) : ¬EitherSign (3*B) u :=
  third_excluded h.caps.2.2 (by have := h.position; omega) s o

theorem Window.deny_short (h : Window B) (force : Required B r)
    (hr : 1028812373984 ≤ r) (n : ℕ) (hn : 0 < n) (hu : n < 3*B)
    (g : Word) (sg : Signs n g) : ¬Vanishes n r g := by
  intro o
  obtain ⟨j,eq⟩ := force _ hn hu _ sg o
  have small : j < 3 := Nat.lt_of_mul_lt_mul_left
    (by rw [←eq,Nat.mul_comm B 3]; exact hu : B*j < B*3)
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rw [mul_zero] at eq
    omega
  · rw [mul_one] at eq
    subst n
    exact h.deny_B sg (o.lower hr)
  · rw [Nat.mul_comm] at eq
    subst n
    exact h.deny_double sg (o.lower hr)

/-- Only a lower bound on the order of the single witness is needed. -/
theorem critical (h : Window B) (force : Required B r)
    (hr : 1028812373984 ≤ r)
    (hw : ∃ f, Signs (3*B) f ∧ Vanishes (3*B) r f) :
    ∃ k, r ≤ k ∧ k < 3*B ∧ Failure (3*B) k :=
  failure_of_witness (by omega) (Nat.mul_pos (by decide) h.positive) hw
    (h.deny_short force hr) (fun _ sg og => h.deny_reflection sg (og.lower hr))

theorem exact_at_critical (h : Window B) (force : Required B r)
    (hr : 1028812373984 ≤ r)
    (hw : ∃ f, Signs (3*B) f ∧ Exact (3*B) r f) :
    Failure (3*B) r := by
  obtain ⟨f,s,o⟩ := hw
  have n0 := Nat.mul_pos (show 0 < 3 by decide) h.positive
  refine ⟨by omega,least_pair ⟨n0,f,s,o.1,fun _ => o.2,by simp⟩ ?_,?_⟩
  · rintro l ⟨hl,g,sg,og,_⟩
    exact le_of_not_gt fun lt => h.deny_short force hr _ hl lt _ sg og
  · rintro l ⟨hl,g,sg,og,ref⟩
    rcases lt_trichotomy l (3*B) with lt|rfl|gt
    · exact (h.deny_short force hr _ hl lt _ sg og).elim
    · exact (h.deny_reflection sg (og.lower hr) ref).elim
    · exact gt

end Shortest
