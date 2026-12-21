import Arithmetic.DenseChecks

/-! Build the n-variable rational linear program from dense remainders. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {p v g q h : Vec} {P V G Q H : ℤ[X]} {n t b : ℕ}

def matrixVec (n : ℕ) (q : Vec) : Fin n → Fin (index q) → ℤ :=
  fun j i => entry (remVec (single j) q) i

def rhsVec (q h : Vec) : Fin (index q) → ℤ :=
  let b := remVec h q
  fun i => entry b i

def realBox (n : ℕ) (q h : Vec) (c : ℚ) : Bool :=
  LP.check (LP.system (matrixVec n q) (rhsVec q h) c)

def fixed (n : ℕ) (r : Bool) (p v g : Vec) (c : ℚ) : Bool :=
  admissible n r p v g && realBox n (times p v) (times p g) c

theorem realBox_eq (eq : Encodes q Q) (eh : Encodes h H) (hq : Q.Monic)
    (n : ℕ) (c : ℚ) : realBox n q h c = LP.check (systems n Q H c) := by
  unfold realBox systems matrixVec rhsVec
  rw [eq.index_eq]
  have ha : (fun (j : Fin n) (i : Fin Q.natDegree) => entry (remVec (single j) q) i) =
      matrix n Q := by
    funext j i
    exact (single_spec _).remVec eq hq i
  have hb : (fun (i : Fin Q.natDegree) => entry (remVec h q) i) = rhs Q H := by
    funext i
    exact eh.remVec eq hq i
  rw [ha,hb]

theorem fixed_iff (ep : Encodes p P) (ev : Encodes v V) (eg : Encodes g G)
    (hp : P.Monic) (hv : V.Monic) (n : ℕ) (r : Bool) (c : ℚ) :
    fixed n r p v g c = true ↔ Feasible n r P V G (c:ℝ) := by
  rw [fixed,Bool.and_eq_true,admissible_iff ep ev eg hp hv,
    realBox_eq (ep.times ev) (ep.times eg) (hp.mul hv),← real_check hp hv]
  rfl

def digits {t b : ℕ} (u : Digits t b) : Vec :=
  tabulate t fun i => if hi : i < t then (u ⟨i,hi⟩).val - (b:ℤ) else 0

theorem digits_spec (u : Digits t b) : Encodes (digits u) (decode u) := by
  apply tabulate_spec (decode_degree u)
  intro i hi
  rw [decode,word_coeff _ hi]

end Arithmetic.Machine
