import LocalXII.BoundBank
import LocalXII.PinnedRows

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
variable {n D w r s b t u v a : ℕ} {e : Entry} {l : Book} {y : Data} {mode : Option ℤ}
/-- Ring gates of the binary tables used for one query on one element.
    Charge all three appearances in halfRead, even if a branch or repeated
    input lets one be shared. Also allow D power computations for the tail. -/
def unitRead (D n : ℕ) (e : Entry) :=
  3 * phaseBudget e.s D n (slot e) + D * (digits n * 6)

def read (D n : ℕ) (l : Book) := (l.map (unitRead D n)).sum

def issued (D n : ℕ) : Book → ℕ
  | [] => 0
  | e::l => issued D n l + read D n l + (e.s.totient+1)

def boundRead (D n : ℕ) :=
  3 * phaseBudget D D n D + D * (digits n * 6)

theorem one_read (h : Small D e) : unitRead D n e ≤ boundRead D n :=
  Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (phase_bound (mem_Icc.mp h.mem).2 h.index n)) _

theorem shrink (h : LeanBook D (e::l)) : Small D e ∧ LeanBook D l :=
  ⟨h.2 _ (.head _),Nat.le_of_succ_le h.1,fun t h' => h.2 t (.tail _ h')⟩

theorem all_read (h : LeanBook D l) :
    read D n l ≤ l.length * boundRead D n := by
  induction l with
  | nil => simp [read]
  | cons e l ih =>
    obtain ⟨a,r⟩ := shrink h
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (one_read a) (ih r)

theorem prior_cost (h : LeanBook D l) :
    issued D n l ≤ l.length * (D * boundRead D n + (D+1)) := by
  induction l with
  | nil => simp [issued]
  | cons e l ih =>
    obtain ⟨a,r⟩ := shrink h
    have le := (Nat.totient_le e.s).trans (mem_Icc.mp a.mem).2
    rw [issued,List.length_cons,Nat.succ_mul,add_assoc]
    exact Nat.add_le_add (ih r) (Nat.add_le_add
      ((all_read r).trans (Nat.mul_le_mul_right _ r.1)) (Nat.add_le_add_right le _))

/-- The selected components of the plan. Binary row work includes the pivot scans
    and back substitution. The next term charges all stored-remainder prefixes
    and one denominator plus one numerator determinant per ticket coordinate.
    w is the number of external calls to readList. -/
def work (D n r w : ℕ) (l : Book) :=
  Direct.Eliminate.steps r r + issued D n l + w * read D n l

def binary (D : ℕ) := D * (D + 2*D*(D+1) + 2*D + 1)

def page (D n w : ℕ) :=
  binary D + D*(D*boundRead D n + (D+1)) + w*(D*boundRead D n)

theorem work_le (h : LeanBook D l) (le : r ≤ D) (n w : ℕ) :
    work D n r w l ≤ page D n w := by
  have f : Direct.Eliminate.steps r r ≤ binary D := by
    refine (Direct.Eliminate.steps_le _ _).trans ?_
    unfold binary
    gcongr
  exact Nat.add_le_add (Nat.add_le_add f ((prior_cost h).trans (Nat.mul_le_mul_right _ h.1)))
    (Nat.mul_le_mul_left _ ((all_read h).trans (Nat.mul_le_mul_right _ h.1)))

end Resources

end
end LocalXII
