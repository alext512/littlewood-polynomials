import LocalXII.AdviceTest

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

/-- Tabulate one row and one accumulator. A step charges a digit read,
a live-bit update, a Pascal-cell update, a signed term and an addition per
index at most k. A zero-index update is charged as an ordinary cell. -/
structure Cursor (k : ℕ) where
  live : Bool
  row : Fin (k+1) → ℕ
  col : Fin (k+1) → ℤ
  charge : ℕ

def ahead (a : Fin (k+1) → ℕ) (j : Fin (k+1)) :=
  if h : j.val = 0 then 1 else a ⟨j.val-1,by omega⟩ + a j

def next (s : Cursor k) (v : ℤ) : Cursor k :=
  ⟨s.live || decide (v ≠ 0),ahead s.row,fun j => s.col j + v*(s.row j:ℤ),
    s.charge + (2 + 3*(k+1))⟩

def scan (k : ℕ) (t : Tape w) : ℕ → Cursor k
  | 0 => ⟨false,fun j => if j.val = 0 then 1 else 0,fun _ => 0,1+2*(k+1)⟩
  | m+1 => next (scan k t m) (digit t m)

def accept (k : ℕ) (t : Tape w) :=
  let s := scan k t w
  s.live && (List.finRange (k+1)).all fun j => decide (s.col j = 0)

def steps (k w : ℕ) := 1+2*(k+1) + w*(2+3*(k+1)) + (k+1)+1

theorem cost (k : ℕ) (t : Tape w) (i : ℕ) :
    (scan k t i).charge + (k+1)+1 = steps k i := by
  induction i with
  | zero => simp [scan,steps]
  | succ i ih =>
    simp only [scan,next,steps,Nat.succ_mul] at ih ⊢
    omega

theorem pascal (k : ℕ) (t : Tape w) (i : ℕ) (j : Fin (k+1)) :
    (scan k t i).row j = i.choose j := by
  induction i generalizing j with
  | zero =>
    change (if j.val = 0 then 1 else 0) = _
    by_cases h : j.val = 0
    · rw [if_pos h,h]; rfl
    · rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega : 0 < j.val)]
  | succ i ih =>
    rw [scan,next]
    change ahead _ j = _
    unfold ahead
    split
    · rename_i h; simp [h]
    · rename_i h
      rw [ih,ih]
      simp only
      generalize hj : j.val = z at *
      cases z with
      | zero => contradiction
      | succ z => exact (Nat.choose_succ_succ i z).symm

end Advice

end
end LocalXII
