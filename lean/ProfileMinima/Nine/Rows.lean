import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Basic

namespace Nine
open Finset

/-! A coordinate j of (X-1)F modulo X^n-1 is F(j-1)-F(j).
The map delta iterates this operation over integers. -/

abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Vec := Row 9
abbrev Triple := Row 3
abbrev Remainder := Fin 6
abbrev Column := Fin 3

variable {n : ℕ} [NeZero n]

def diff (x : Row n) : Row n := fun i => x (i-1) - x i
def delta : ℕ → Row n → Row n
  | 0, x => x
  | d+1, x => diff (delta d x)
def Cyclic (k : ℕ) (x : Row n) : Prop := ∃ y, delta k y = x

theorem delta_add (a b : ℕ) (x : Row n) : delta (a+b) x = delta a (delta b x) := by
  induction a with
  | zero => simp [delta]
  | succ a ih => rw [Nat.succ_add,delta,ih,delta]

theorem delta_succ (a : ℕ) (x : Row n) : delta (a+1) x = delta a (diff x) :=
  delta_add a 1 x

theorem diff_sub (x y : Row n) : diff (x-y) = diff x - diff y := by
  funext i
  simp [diff]
  ring

theorem diff_smul (t : ℤ) (x : Row n) : diff (t • x) = t • diff x := by
  funext i
  simp [diff]
  ring

theorem delta_sub (a : ℕ) (x y : Row n) :
    delta a (x-y) = delta a x - delta a y := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [delta, ih, diff_sub]

theorem delta_smul (a : ℕ) (t : ℤ) (x : Row n) :
    delta a (t • x) = t • delta a x := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [delta, ih, diff_smul]

theorem delta_neg (a : ℕ) (x : Row n) : delta a (-x) = -delta a x := by
  simpa using delta_smul a (-1) x

theorem delta_sum (a : ℕ) (x y : Row n) : delta a (x+y) = delta a x + delta a y := by
  rw [← sub_neg_eq_add,delta_sub,delta_neg,sub_neg_eq_add]

variable {x y : Row n} {a : ℕ}

theorem Cyclic.sub (hx : Cyclic a x) (hy : Cyclic a y) : Cyclic a (x-y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u-v,delta_sub _ _ _⟩

theorem Cyclic.add (hx : Cyclic a x) (hy : Cyclic a y) : Cyclic a (x+y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u+v,delta_sum _ _ _⟩

theorem Cyclic.smul (hx : Cyclic a x) (t : ℤ) : Cyclic a (t • x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨t • u,delta_smul _ _ _⟩

theorem Cyclic.more (hx : Cyclic a x) (b : ℕ) : Cyclic (b+a) (delta b x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u,delta_add _ _ _⟩

theorem Cyclic.less (hx : Cyclic a x) {b : ℕ} (h : b ≤ a) : Cyclic b x := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨delta (a-b) u,by rw [← delta_add,Nat.add_sub_of_le h]⟩

theorem Cyclic.neg (hx : Cyclic a x) : Cyclic a (-x) := by simpa using hx.smul (-1)

theorem cyclic_zero (a : ℕ) : Cyclic a (0 : Row n) := by
  have e : delta a (0:Row n) = 0 := by simpa using delta_smul a 0 (0:Row n)
  exact ⟨0,e⟩

end Nine
