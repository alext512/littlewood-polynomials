import LocalXII.ChosenD

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Direct
open SignReserve
open scoped Classical
namespace Eliminate
abbrev F := ZMod 2
abbrev Point := ℕ → F
structure Row where
  cell : Point
  rhs : F
abbrev Sheet := ℕ → Row
def total (a : Row) (m : ℕ) (x : Point) := ∑ i ∈ range m, x i * a.cell i

def Fits (S : Sheet) (r m : ℕ) (x : Point) := ∀ i < r, total (S i) m x = (S i).rhs

def active (S : Sheet) (r m : ℕ) := (range r).filter (fun i => (S i).cell m ≠ 0)

def select (S : Sheet) (r m : ℕ) : Row :=
  if h : (active S r m).Nonempty then S ((active S r m).min' h) else ⟨fun _ => 0,0⟩

def shrink (m : ℕ) (p a : Row) : Row :=
  ⟨fun j => a.cell j - a.cell m * p.cell j, a.rhs - a.cell m * p.rhs⟩

def back (m : ℕ) (p : Row) (x : Point) : Point :=
  fun i => if i = m then p.rhs - total p m x else x i

def solve (r : ℕ) : ℕ → Sheet → Point
  | 0,_ => fun _ => 0
  | m+1,S =>
    let p := select S r m
    let x := solve r m (fun i => shrink m p (S i))
    back m p x

theorem shrink_sum (p a : Row) (x : Point) (m : ℕ) :
    total (shrink m p a) m x = total a m x - a.cell m * total p m x := by
  rw [total,total,total,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [shrink]; ring

theorem restore (p a : Row) (x : Point) (m : ℕ) :
    total a (m+1) (back m p x) = a.rhs ↔ total (shrink m p a) m x = (shrink m p a).rhs := by
  have eq : total a m (back m p x) = total a m x := by
    refine sum_congr rfl fun i hi => ?_
    rw [back,if_neg (mem_range.mp hi).ne]
  rw [total,Finset.sum_range_succ,← total,eq,back,if_pos rfl,shrink_sum]
  change _ ↔ _ = a.rhs - a.cell m * p.rhs
  conv_lhs => rw [← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  rw [show total a m x + (p.rhs - total p m x) * a.cell m - a.rhs =
    total a m x - a.cell m * total p m x - (a.rhs - a.cell m * p.rhs) by ring]

end Eliminate

end Direct

end
end LocalXII
