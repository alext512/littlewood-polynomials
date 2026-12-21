import Rays.Cycle
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Literal finite words and their sums on residue classes. -/
namespace Rays
open Polynomial Finset

def Signs {n : ℕ} (a : Fin n → ℤ) := ∀ j, a j = 1 ∨ a j = -1

noncomputable def word {n : ℕ} (a : Fin n → ℤ) : ℤ[X] :=
  ∑ j : Fin n, C (a j) * X^j.val

def fiber (n q i : ℕ) : Finset (Fin n) := univ.filter (fun j => j.val % q = i)

def total {n : ℕ} (a : Fin n → ℤ) (q i : ℕ) := ∑ j ∈ fiber n q i, a j

theorem word_slot {n : ℕ} (a : Fin n → ℤ) (q i : ℕ) :
    slot q i (word a) = total a q i := by
  simp only [word, map_sum, read_term, total, fiber, sum_filter]

def size (n q i : ℕ) := (n + q - 1 - i)/q

theorem size_iff {n q i s : ℕ} (hq : 0 < q) (hi : i < q) :
    size n q i = s ↔ n ≤ i + q*s ∧ i + q*s < n + q := by
  have he (v : ℕ) : v ≤ size n q i ↔ n ≥ i + q*v + 1 - q := by
    rw [size, Nat.le_div_iff_mul_le hq, Nat.mul_comm v q]
    omega
  have e0 := he s
  have e1 := he (s+1)
  rw [Nat.mul_succ] at e1
  omega

theorem fiber_card (n : ℕ) {q i : ℕ} (hq : 0 < q) (hi : i < q) :
    (fiber n q i).card = size n q i := by
  have h := (size_iff (n:=n) hq hi).mp rfl
  have ok : ∀ j ∈ range (size n q i), i + q*j < n := by
    intro j hj
    have hl := Nat.mul_le_mul_left q (show j+1 ≤ size n q i from mem_range.mp hj)
    rw [Nat.mul_succ] at hl
    omega
  symm
  rw [← card_range (size n q i)]
  apply card_bij (fun j hj => (⟨i + q*j, ok j hj⟩ : Fin n))
  · intro j hj
    simp [fiber, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · intro x hx y hy he
    have hl := congrArg Fin.val he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hl)
  · intro j hj
    have hj' := (mem_filter.mp hj).2
    have he : i + q*(j.val/q) = j.val := by rw [← hj', Nat.mod_add_div]
    refine ⟨j.val/q, mem_range.mpr ?_, Fin.ext he⟩
    by_contra hn
    have hl := Nat.mul_le_mul_left q (Nat.le_of_not_gt hn)
    omega

def Bounds (s : ℕ) (u : ℤ) : Prop :=
  -(s : ℤ) ≤ u ∧ u ≤ s ∧ u%2 = (s:ℤ)%2

theorem sum_bounds {n : ℕ} {a : Fin n → ℤ} (ha : Signs a) (t : Finset (Fin n)) :
    Bounds t.card (∑ j ∈ t, a j) := by
  induction t using Finset.induction_on with
  | empty => simp [Bounds]
  | @insert j s hj ih =>
    rw [sum_insert hj, card_insert_of_not_mem hj]
    unfold Bounds at ih ⊢
    rcases ha j with h|h <;> rw [h] <;> omega

theorem total_bounds {n q i : ℕ} {a : Fin n → ℤ} (ha : Signs a) (hq : 0 < q)
    (hi : i < q) : Bounds (size n q i) (total a q i) := by
  rw [← fiber_card n hq hi]
  exact sum_bounds ha _

end Rays
