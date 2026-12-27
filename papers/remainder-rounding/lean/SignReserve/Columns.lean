import SignReserve.Entry

namespace SignReserve
open Finset Polynomial
variable {r n : ℕ}

def readCell (T : List (List ℤ)) (i : ℕ) (j : Fin r) : ℤ :=
  ((T[i]?.getD [])[j.val]?).getD 0

def nextRow (c : ZV r) (T : List (List ℤ)) (i : ℕ) : ZV r :=
  if i < r then fun j => if i = j.val then 1 else 0
  else -∑ l : Fin r, c l • readCell T (i-r+l.val)

/-- Store each row as a list, without recursively recomputing its entries. -/
def table (c : ZV r) : ℕ → List (List ℤ)
  | 0 => []
  | i+1 =>
    let T := table c i
    T ++ [List.ofFn (nextRow c T i)]

def columns (c : ZV r) (i : ℕ) : ZV r := readCell (table c (i+1)) i

theorem table_size (c : ZV r) (n : ℕ) : (table c n).length = n := by
  induction n with
  | zero => rfl
  | succ i ih => simp [table,ih]

theorem row_size (c : ZV r) (n : ℕ) : ∀ l ∈ table c n, l.length = r := by
  induction n with
  | zero => simp [table]
  | succ i ih =>
    intro l hl
    rw [table,List.mem_append,List.mem_singleton] at hl
    exact hl.elim (ih l) (by rintro rfl; exact List.length_ofFn)

variable {L G : ℤ[X]} {d : ℕ}

theorem table_column (h : Signed L d) (g : GcdOf L d G) (n i : ℕ) (hi : i < n) :
    readCell (table (fun j : Fin G.natDegree => G.coeff j.val) n) i = column G i := by
  let c : ZV G.natDegree := fun j => G.coeff j.val
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    let T := table c n
    have length : T.length = n := table_size c n
    change readCell (T ++ [List.ofFn (nextRow c T n)]) i = column G i
    by_cases small : i < n
    · funext j
      rw [readCell,List.getElem?_append_left (small.trans_eq length.symm)]
      exact congrFun (ih i small) j
    have e : i = n := by omega
    subst i
    have last : readCell (T ++ [List.ofFn (nextRow c T n)]) n = nextRow c T n := by
      funext j
      simp only [readCell,List.getElem?_append_right length.le,length,Nat.sub_self,
        List.getElem?_cons_zero,Option.getD_some,List.getElem?_ofFn,dif_pos j.isLt,Fin.eta]
    rw [last,nextRow]
    split
    next sm => exact funext fun j => (init_col g sm j).symm
    next ge =>
      have recn := recurrence g h (n-G.natDegree)
      rw [Nat.sub_add_cancel (by omega)] at recn
      rw [recn,← Fin.sum_univ_eq_sum_range]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      change c j • readCell T _ = c j • _
      exact congrArg (fun z : ZV G.natDegree => c j • z) (ih _ (by omega))

theorem columns_exact (h : Signed L d) (g : GcdOf L d G) :
    columns (fun j : Fin G.natDegree => G.coeff j.val) = column G :=
  funext fun i => table_column h g (i+1) i (Nat.lt_succ_self _)

end SignReserve
