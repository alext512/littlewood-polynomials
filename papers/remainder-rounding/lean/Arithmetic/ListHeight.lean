import Arithmetic.RemainderSize
import Arithmetic.Budget
import Arithmetic.Reversal
import Arithmetic.Classes
import Arithmetic.Transport

/-! A bound on the actual reduced integer class. Nothing in the input
certificate, such as a prior bound on an unreduced representative or its
reversal grade, occurs on the right. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def integerHeight (n d : ℕ) := remainderHeight n d * (d+1)^d

variable {P V G : ℤ[X]} {n d : ℕ} {r : Bool} {c : ℝ} {w : ℕ → ℝ}

theorem word_height (hw : ∀ j < n, |w j| ≤ 1) :
    CoeffBound (wordPoly ℂ n (fun j => (w j:ℂ))) 1 := by
  intro i
  by_cases hi : i < n
  · rw [word_coeff _ hi,Complex.norm_real,Real.norm_eq_abs]
    exact hw _ hi
  by_cases h : n = 0
  · simp [wordPoly,h]
  · rw [coeff_eq_zero_of_natDegree_lt (show (wordPoly ℂ n fun j => (w j:ℂ)).natDegree < i by
      exact (word_degree _ _).trans_lt (by omega)),norm_zero]
    norm_num

theorem Realizes.complex_remainder (h : Realizes n P V G w) (hp : P.Monic) (hv : V.Monic) :
    wordPoly ℂ n (fun j => (w j:ℂ)) %ₘ (P*V).map toC =
      P.map toC * (G %ₘ V).map toC := by
  have he := congrArg (fun Q => Q.map rC) ((Realizes.remainder_iff hp hv).mp h)
  dsimp only at he
  rw [map_modByMonic _ ((hp.mul hv).map toReal),map_modByMonic _ ((hp.mul hv).map toReal),
    word_map,rC_toReal,rC_toReal,Polynomial.map_mul,Polynomial.map_mul,
    mul_mod_mul (hp.map toC) (hv.map toC),← map_modByMonic _ hv] at he
  rw [Polynomial.map_mul]
  exact he

theorem height_choose (h : P.natDegree ≤ d) :
    d.choose P.natDegree ≤ (d+1)^d := by
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ d) _).trans
    (Nat.pow_le_pow_right (by omega) h))

theorem Feasible.height (h : Feasible n r P V G c) (hc : c ≤ 1) (hp : P.Monic)
    (hv : V.Monic) (hu : UnitRoots ((P*V).map toC)) (i : ℕ) :
    ((G %ₘ V).coeff i).natAbs ≤ integerHeight n (P*V).natDegree := by
  obtain ⟨_,w,hw,he⟩ := h
  let d := (P*V).natDegree
  let A := wordPoly ℂ n (fun j => (w j:ℂ))
  let Q := (P*V).map toC
  have hQ : Q.Monic := (hp.mul hv).map toC
  have hd : Q.natDegree = d := (hp.mul hv).natDegree_map _
  have hP : P.map toC ∣ Q := by unfold Q; rw [Polynomial.map_mul]; exact dvd_mul_right _ _
  have hU := hu.of_dvd hP
  have ha : A.natDegree ≤ n := (word_degree _ _).trans (Nat.sub_le _ _)
  have he' : (A %ₘ Q).natDegree ≤ d :=
    (natDegree_le_natDegree (degree_modByMonic_le _ hQ)).trans_eq hd
  have hh := remainder_height hQ hu ha (word_height fun j hj => (hw j hj).trans hc)
  rw [hd] at hh
  have ht := quotient_height (hp.map toC) hU he' hh i
  have hrem : A %ₘ Q = P.map toC * (G %ₘ V).map toC := he.complex_remainder hp hv
  rw [hrem,mul_divByMonic_cancel_left _ (hp.map toC),coeff_map,hp.natDegree_map] at ht
  have hp' : P.natDegree ≤ d := by
    unfold d
    rw [natDegree_mul hp.ne_zero hv.ne_zero]
    omega
  have he'' := ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (height_choose hp'))
    (Nat.cast_nonneg _))
  simp only [toC,Int.coe_castRingHom,Complex.norm_intCast] at he''
  unfold integerHeight
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact_mod_cast he''

end
end Arithmetic
