import Arithmetic.Words
import Arithmetic.Grade

/-! Executable finite coefficient vectors, lowest degree first. The empty vector
and vectors with trailing zeroes are allowed. -/
namespace Arithmetic.Machine
open Finset Polynomial

abbrev Vec := List ℤ

def entry (p : Vec) (i : ℕ) : ℤ := if h : i < p.length then p[i] else 0
def tabulate (n : ℕ) (f : ℕ → ℤ) : Vec := List.ofFn (fun j : Fin n => f j)

def Encodes (p : Vec) (P : ℤ[X]) : Prop := ∀ i, entry p i = P.coeff i

variable {p q : Vec} {P Q : ℤ[X]} {n i : ℕ}

theorem entry_tabulate (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    entry (tabulate n f) i = if i < n then f i else 0 := by
  by_cases hi : i < n
  · simp [entry,tabulate,hi]
  simp [entry,tabulate,hi]

theorem Encodes.beyond (hp : Encodes p P) (hi : p.length ≤ i) : P.coeff i = 0 := by
  rw [← hp,entry,dif_neg (not_lt.mpr hi)]

theorem Encodes.bound (hp : Encodes p P) : P.natDegree ≤ p.length :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => hp.beyond h.le

theorem Encodes.span (hp : Encodes p P) : P.degree < (p.length : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr fun _ h => hp.beyond h

theorem tabulate_spec {f : ℕ → ℤ} (h : P.degree < (n : WithBot ℕ))
    (hf : ∀ i < n, f i = P.coeff i) : Encodes (tabulate n f) P := by
  intro i
  rw [entry_tabulate]
  split_ifs with hi
  · exact hf i hi
  exact ((degree_lt_iff_coeff_zero _ _).mp h i (le_of_not_gt hi)).symm

theorem table_spec {f : ℕ → ℤ} (h : P.natDegree < n)
    (hf : ∀ i < n, f i = P.coeff i) : Encodes (tabulate n f) P :=
  tabulate_spec (degree_le_natDegree.trans_lt (by exact_mod_cast h)) hf

def index (p : Vec) := ((range p.length).filter (fun i => entry p i ≠ 0)).sup id

theorem Encodes.index_eq (hp : Encodes p P) : index p = P.natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have h := (mem_filter.mp hi).2
    exact le_of_not_gt fun h' => h ((hp i).trans (coeff_eq_zero_of_natDegree_lt h'))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i < p.length
  · by_contra hn
    exact not_le_of_gt hi (Finset.le_sup (f:=id) (mem_filter.mpr
      ⟨mem_range.mpr he,by rwa [hp]⟩))
  exact hp.beyond (le_of_not_gt he)

def single (j : ℕ) : Vec := tabulate (j+1) fun i => if i = j then 1 else 0

theorem single_spec (j : ℕ) : Encodes (single j) (X^j) := by
  apply table_spec
  · rw [natDegree_X_pow]; omega
  · exact fun i _ => (coeff_X_pow j i).symm

def constWord (n : ℕ) : Vec := tabulate n fun _ => 1

theorem constWord_spec (n : ℕ) : Encodes (constWord n) (ones ℤ n) := by
  rw [← word_const]
  apply tabulate_spec
  · cases n with
    | zero => simp [wordPoly]
    | succ n =>
      apply degree_le_natDegree.trans_lt
      exact_mod_cast (word_degree (n+1) (fun _ => (1:ℤ))).trans_lt (by omega : n+1-1 < n+1)
  · intro i hi
    rw [word_coeff _ hi]

theorem empty_spec : Encodes [] 0 := by
  intro i
  simp [entry]

theorem one_spec : Encodes (single 0) 1 := by simpa only [pow_zero] using single_spec 0

def flipVec (p : Vec) : Vec := tabulate (index p + 1) fun i => entry p (index p-i)

theorem Encodes.flipVec_spec (hp : Encodes p P) : Encodes (flipVec p) P.reverse := by
  unfold flipVec
  rw [hp.index_eq]
  apply table_spec
  · exact (reflect_le (le_refl P.natDegree)).trans_lt (Nat.lt_succ_self _)
  · intro i hi
    rw [hp,coeff_reverse,revAt_le (by omega)]

end Arithmetic.Machine
