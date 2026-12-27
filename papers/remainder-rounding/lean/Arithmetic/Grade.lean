import Arithmetic.Transport

/-! Signed grade reversal, including multiples of a reciprocal polynomial. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {l k n : ℕ} {P Q : R[X]}

def turn (k l : ℕ) (Q : R[X]) := C ((-1:R)^k) * reflect l Q

theorem turn_coeff (k l i : ℕ) (Q : R[X]) :
    (turn k l Q).coeff i = (-1:R)^k * Q.coeff (revAt l i) := by
  rw [turn,coeff_C_mul,coeff_reflect]

theorem sign_sq (k : ℕ) : ((-1:R)^k) * ((-1:R)^k) = 1 := by
  rw [← mul_pow,neg_mul_neg,one_mul,one_pow]

theorem turn_turn (k l : ℕ) (Q : R[X]) : turn k l (turn k l Q) = Q := by
  ext i
  rw [turn_coeff,turn_coeff,revAt_invol,← mul_assoc,sign_sq,one_mul]

theorem turn_map (k l : ℕ) (Q : R[X]) (f : R →+* S) :
    (turn k l Q).map f = turn k l (Q.map f) := by
  rw [turn,Polynomial.map_mul,map_C,turn,reflect_map,_root_.map_pow f,_root_.map_neg f,_root_.map_one f]

theorem turn_add (k l : ℕ) (P Q : R[X]) :
    turn k l (P+Q) = turn k l P + turn k l Q := by rw [turn,reflect_add,mul_add]; rfl

theorem turn_sub (k l : ℕ) (P Q : R[X]) :
    turn k l (P-Q) = turn k l P - turn k l Q := by rw [turn,reflect_sub,mul_sub]; rfl

theorem turn_scale (k l : ℕ) (c : R) (Q : R[X]) :
    turn k l (C c * Q) = C c * turn k l Q := by
  rw [turn,reflect_C_mul,turn,mul_left_comm]

theorem reflect_le (h : Q.natDegree ≤ l) : (reflect l Q).natDegree ≤ l := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_reflect,revAt_eq_self_of_lt hi]
  exact coeff_eq_zero_of_natDegree_lt (h.trans_lt hi)

theorem turn_le (k : ℕ) (h : Q.natDegree ≤ l) : (turn k l Q).natDegree ≤ l :=
  (natDegree_C_mul_le _ _).trans (reflect_le h)

theorem turn_mul (hp : P.reverse = C ((-1:R)^k) * P)
    (hl : P.natDegree ≤ l) (hq : Q.natDegree ≤ l - P.natDegree) :
    turn k l (P*Q) = P * reflect (l - P.natDegree) Q := by
  have he := reflect_mul P Q (le_refl P.natDegree) hq
  rw [Nat.add_sub_of_le hl,← reverse,hp] at he
  rw [turn,he,← mul_assoc,← mul_assoc,← _root_.map_mul,sign_sq,_root_.map_one,one_mul]

theorem word_of_coeff (hn : 0 < n) (h : P.natDegree ≤ n-1) :
    wordPoly R n P.coeff = P := by
  ext i
  by_cases hi : i < n
  · exact word_coeff _ hi
  · rw [coeff_eq_zero_of_natDegree_lt ((word_degree n _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt (by omega))]

theorem turn_ones (k n : ℕ) : turn k (n-1) (ones (ZMod 2) n) = ones (ZMod 2) n := by
  rw [← word_const,turn,word_reflect,show (-1:ZMod 2) = 1 by decide,one_pow,_root_.map_one,one_mul]

theorem turn_fixed_iff (hn : 0 < n) {H : ℤ[X]} (hH : H.natDegree ≤ n-1) :
    turn k (n-1) H = H ↔ Mirror n k H.coeff := by
  constructor
  · intro h j hj
    have e := congrArg (fun F : ℤ[X] => F.coeff (n-1-j)) h.symm
    dsimp only at e
    rw [turn_coeff,revAt_le (by omega),show n-1-(n-1-j) = j by omega] at e
    exact e
  · intro h
    ext j
    by_cases hj : j < n
    · rw [turn_coeff,revAt_le (by omega),h j hj,← mul_assoc,sign_sq,one_mul]
    · rw [coeff_eq_zero_of_natDegree_lt ((turn_le k hH).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hH.trans_lt (by omega))]

end
end Arithmetic
