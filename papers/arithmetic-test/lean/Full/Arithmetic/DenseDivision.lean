import Arithmetic.DenseRing
import Arithmetic.Columns

/-! Long division by a monic polynomial. Fuel is exactly the length of the
coefficient vector, with no truncation of the resulting remainder. -/
namespace Arithmetic.Machine
open Finset Polynomial

variable {p v : Vec} {P V : ℤ[X]} {n d : ℕ}

def cancel (p v : Vec) (d n : ℕ) : Vec :=
  let c := entry p n
  tabulate n fun i => entry p i - c * (if n-d ≤ i then entry v (i-(n-d)) else 0)

def steps (v : Vec) (d : ℕ) : ℕ → Vec → Vec
  | 0, p => p
  | n+1, p => if n < d then p else steps v d n (cancel p v d n)

def remVec (p v : Vec) := steps v (index v) p.length p

noncomputable section

def subtractTerm (P V : ℤ[X]) (n : ℕ) :=
  P - C (P.coeff n) * (X^(n-V.natDegree) * V)

theorem subtractTerm_lt (hv : V.Monic) (hn : V.natDegree ≤ n)
    (hp : P.degree < ((n+1 : ℕ) : WithBot ℕ)) :
    (subtractTerm P V n).degree < (n : WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [subtractTerm,coeff_sub,coeff_C_mul,coeff_X_pow_mul',if_pos (by omega)]
  rcases hi.eq_or_lt with rfl|hl
  · rw [show n - (n-V.natDegree) = V.natDegree by omega,hv.coeff_natDegree,mul_one,sub_self]
  · have he := (degree_lt_iff_coeff_zero _ _).mp hp i (by omega)
    rw [he,coeff_eq_zero_of_natDegree_lt (show V.natDegree < i-(n-V.natDegree) by omega),
      mul_zero,sub_zero]

theorem cancel_spec (hp : Encodes p P) (he : Encodes v V) (hv : V.Monic)
    (hn : V.natDegree ≤ n) (hb : P.degree < ((n+1 : ℕ) : WithBot ℕ)) :
    Encodes (cancel p v V.natDegree n) (subtractTerm P V n) := by
  unfold cancel
  dsimp only
  apply tabulate_spec (subtractTerm_lt hv hn hb)
  intro i _
  unfold Encodes at hp he
  simp only [hp,he,subtractTerm,coeff_sub,coeff_C_mul,coeff_X_pow_mul']

theorem steps_spec (he : Encodes v V) (hv : V.Monic) (hp : Encodes p P)
    (hb : P.degree < (n:WithBot ℕ)) :
    Encodes (steps v V.natDegree n p) (P %ₘ V) := by
  induction n generalizing p P with
  | zero =>
    rw [steps,(modByMonic_eq_self_iff hv).mpr
      (hb.trans_le (by rw [degree_eq_natDegree hv.ne_zero]; exact_mod_cast Nat.zero_le _))]
    exact hp
  | succ n ih =>
    rw [steps]
    split_ifs with h
    · have hlt : P.degree < V.degree := by
        rw [degree_eq_natDegree hv.ne_zero]
        exact hb.trans_le (by exact_mod_cast (show n+1 ≤ V.natDegree by omega))
      rwa [(modByMonic_eq_self_iff hv).mpr hlt]
    have hn := le_of_not_gt h
    have hu : V ∣ P - subtractTerm P V n := by
      rw [subtractTerm,sub_sub_cancel]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rw [coeff_mod_congr hv hu]
    exact ih (cancel_spec hp he hv hn hb) (subtractTerm_lt hv hn hb)

theorem Encodes.remVec (hp : Encodes p P) (he : Encodes v V) (hv : V.Monic) :
    Encodes (remVec p v) (P %ₘ V) := by
  rw [Machine.remVec,he.index_eq]
  exact steps_spec he hv hp hp.span

end

end Arithmetic.Machine
