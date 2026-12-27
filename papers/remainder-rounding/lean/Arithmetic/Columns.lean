import Arithmetic.Local
import Arithmetic.Fourier
import Mathlib.Algebra.Polynomial.RingDivision

/-! Integer columns of the monomial remainders. These record exactly
the required congruence, without any choice of embeddings or basis. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {n l : ℕ} {P Q W : R[X]}

def coord (P : R[X]) (j i : ℕ) := ((X^j) %ₘ P).coeff i

theorem coord_map (hp : P.Monic) (f : R →+* S) (j i : ℕ) :
    coord (P.map f) j i = f (coord P j i) := by
  rw [coord,coord,← coeff_map,map_modByMonic f hp,Polynomial.map_pow,map_X]

theorem coeff_mod_word (P : R[X]) (n : ℕ) (w : ℕ → R) (i : ℕ) :
    (wordPoly R n w %ₘ P).coeff i = ∑ j ∈ range n, w j * coord P j i := by
  rw [← modByMonicHom_apply,wordPoly,_root_.map_sum,finset_sum_coeff]
  apply sum_congr rfl
  intro j _
  rw [C_mul',map_smul,coeff_smul,modByMonicHom_apply,smul_eq_mul,coord]

theorem coeff_mod (P : R[X]) (hQ : Q.natDegree < n) (i : ℕ) :
    (Q %ₘ P).coeff i = ∑ j ∈ range n, Q.coeff j * coord P j i := by
  simpa only [word_of_coeff (show 0 < n by omega) (show Q.natDegree ≤ n-1 by omega)] using
    coeff_mod_word P n Q.coeff i

theorem rem_ext (hp : P.Monic)
    (h : ∀ i : Fin P.natDegree, (Q %ₘ P).coeff i = (W %ₘ P).coeff i) : P ∣ Q - W := by
  by_cases h1 : P = 1
  · rw [h1]; exact one_dvd _
  rw [← modByMonic_eq_zero_iff_dvd hp,sub_modByMonic,sub_eq_zero]
  ext i
  by_cases hi : i < P.natDegree
  · exact h ⟨i,hi⟩
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt Q hp h1).trans_le (le_of_not_gt hi)),
    coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt W hp h1).trans_le (le_of_not_gt hi))]

theorem coord_kills (hp : P.Monic) (hQ : Q.natDegree < n) (hd : P ∣ Q) (i : ℕ) :
    ∑ j ∈ range n, Q.coeff j * coord P j i = 0 := by
  rw [← coeff_mod P hQ,(modByMonic_eq_zero_iff_dvd hp).mpr hd,coeff_zero]

theorem coord_recurs [Nontrivial R] (hp : P.Monic) (n i : ℕ) :
    Recurs n P (fun j => coord P j i) := by
  apply Vanishes.recurs
  intro Q hQ hd
  rw [drive_range _ _ _ hQ]
  simpa only [zero_add] using coord_kills hp hQ hd i

theorem coeff_mod_congr (hp : P.Monic) (hd : P ∣ Q - W) : Q %ₘ P = W %ₘ P := by
  rwa [← modByMonic_eq_zero_iff_dvd hp,sub_modByMonic,sub_eq_zero] at hd

theorem reverse_map_monic [Nontrivial S] (hp : P.Monic) (f : R →+* S) :
    (P.map f).reverse = P.reverse.map f := by
  rw [reverse,reverse,hp.natDegree_map,reflect_map]

theorem cast_reverse {P : ℤ[X]} (hp : P.Monic) {k : ℕ}
    (hr : P.reverse = C ((-1:ℤ)^k) * P) :
    (P.map toReal).reverse = C ((-1:ℝ)^k) * P.map toReal := by
  rw [reverse_map_monic hp,hr,Polynomial.map_mul,map_C,_root_.map_pow toReal,
    _root_.map_neg toReal,_root_.map_one toReal]

namespace Fourier
open Biased

variable {n L k : ℕ} {P H : ℤ[X]}

def plain (n : ℕ) (P : ℤ[X]) : Table n P.natDegree :=
  fun j i => coord P j i

def phase (P : ℤ[X]) (a : Mode P.natDegree L) (j : ℕ) : ℝ :=
  (2 / (L:ℝ)) * ∑ i, (a i).val * ((coord P j i:ℤ) : ℝ)

theorem phase_recurs (hp : P.Monic) (n : ℕ) (a : Mode P.natDegree L) :
    Recurs n (P.map toReal) (phase P a) := by
  apply Vanishes.recurs
  intro Q hQ hd
  rw [drive_range _ _ _ hQ]
  simp only [zero_add,phase,← mul_assoc,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have h := coord_kills (hp.map toReal) hQ hd i
  simp only [coord_map hp, toReal,Int.coe_castRingHom] at h
  calc _
      = (2 / (L:ℝ)) * (a i).val * ∑ j ∈ range n, Q.coeff j * ((coord P j i:ℤ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h,mul_zero]

end Fourier
end
end Arithmetic
