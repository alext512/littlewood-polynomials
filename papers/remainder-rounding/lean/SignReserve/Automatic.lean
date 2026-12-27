import SignReserve.Rank
import SignReserve.Columns
import SignReserve.Decision

namespace SignReserve
open Finset Polynomial
variable {d n q r : ℕ} {L G : ℤ[X]} {Q : Query} {D : DetZ}

/-- Use the least prime in the printed range. Only d is needed for the search. -/
def firstPrime (d : ℕ) :=
  (insert (2*d+1) ((range (2*d+1)).filter (fun t => d < t ∧ t.Prime))).min'
    ⟨_,mem_insert_self ..⟩

theorem firstPrime_spec (pr : q.Prime) (lo : d < q) (hi : q ≤ 2*d) :
    (firstPrime d).Prime ∧ d < firstPrime d ∧ firstPrime d ≤ q := by
  let T := (range (2*d+1)).filter (fun t => d < t ∧ t.Prime)
  have e : q ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),lo,pr⟩
  have le : firstPrime d ≤ q := min'_le (insert (2*d+1) T) _ (mem_insert_of_mem e)
  have good : firstPrime d ∈ insert (2*d+1) T := min'_mem _ _
  have g := (mem_filter.mp ((mem_insert.mp good).resolve_left (by omega))).2
  exact ⟨g.2,g.1,le⟩

def fixedSites (Q : Query) (D : DetZ) (d n : ℕ) (l : Fin (d+1) → ℤ)
    (B : Finset ℕ) : Finset ℕ :=
  let f := inputRow l
  let r := discover Q f d
  let V := columns (recoverLow Q D f d r)
  if size : r ≤ n then (ready f V d (firstPrime d) size (D (Fin r)) B).mask else ∅

/-- All input arrays are finite. The target a is read in its first r places.
The return value is used on the interval [0,n). -/
def construct (Q : Query) (D : DetZ) (d n : ℕ) (l : Fin (d+1) → ℤ)
    (B : Finset ℕ) (p a : ℕ → ℤ) : ℕ → ℤ :=
  let f := inputRow l
  let r := discover Q f d
  let V := columns (recoverLow Q D f d r)
  if size : r ≤ n then decideRun Q D f V d (firstPrime d) size B p (fun i => a i.val)
  else fun _ => 1

variable {B : Finset ℕ}

theorem sites_eq (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime) (lo : d < q)
    (cq : ExactQuery Q) (cd : ExactDet D) (size : G.natDegree ≤ n) :
    fixedSites Q D d n (data L d) B =
      (ready L.coeff (column G) d (firstPrime d) size (D (Fin G.natDegree)) B).mask := by
  dsimp only [fixedSites]
  rw [inputRow_eq h,discover_exact h g pr lo cq,low_exact h g pr lo cq cd,
    columns_exact h g,dif_pos size]

theorem construct_eq (h : Signed L d) (g : GcdOf L d G) (pr : q.Prime) (lo : d < q)
    (cq : ExactQuery Q) (cd : ExactDet D) (size : G.natDegree ≤ n) (p a : ℕ → ℤ) :
    construct Q D d n (data L d) B p a =
      decideRun Q D L.coeff (column G) d (firstPrime d) size B p (fun i => a i.val) := by
  dsimp only [construct]
  rw [inputRow_eq h,discover_exact h g pr lo cq,low_exact h g pr lo cq cd,
    columns_exact h g,dif_pos size]

end SignReserve
