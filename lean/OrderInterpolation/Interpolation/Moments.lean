import Interpolation.Phase

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! A factor X−z kills one degree of the polynomial weight after
taking the forward difference. This includes the constant and zero cases. -/

variable {R : Type*} [CommRing R] {k : ℕ}

def applySeq (g : ℕ → R) : R[X] →+ R where
  toFun P := P.sum fun j a => a * g j
  map_zero' := sum_zero_index _
  map_add' P Q := sum_add_index P Q _ (by simp) (by intros;rw [add_mul])

theorem apply_mono (g : ℕ → R) (n : ℕ) (a : R) :
    applySeq g (monomial n a) = a * g n :=
  sum_monomial_index a (fun j b => b * g j) (by simp)

theorem apply_pair (g : ℕ → R) (H : ℤ[X]) :
    applySeq g (H.map (Int.castRingHom R)) = pair g H := by
  induction H using Polynomial.induction_on' with
  | add P Q a b => rw [Polynomial.map_add,map_add,map_add,a,b]
  | monomial n a => rw [Polynomial.map_monomial,apply_mono,mono_pair];rfl

def weighted (z : R) (P : R[X]) (j : ℕ) := z^j * P.eval (j:R)
def diff (P : R[X]) := P.comp (X+C 1) - P

theorem shift (z : R) (P H : R[X]) :
    applySeq (weighted z P) ((X-C z)*H) = z * applySeq (weighted z (diff P)) H := by
  induction H using Polynomial.induction_on' with
  | add A B a b => rw [mul_add,map_add,map_add,a,b,mul_add]
  | monomial n a =>
    rw [sub_mul,X_mul_monomial,C_mul_monomial,map_sub,apply_mono,apply_mono,apply_mono]
    simp only [weighted,diff,eval_sub,eval_comp,eval_add,eval_X,eval_C,Nat.cast_succ,pow_succ]
    ring

variable [IsDomain R]

theorem smaller {P : R[X]} (deg : P.degree < ↑(k+1 : ℕ)) :
    (diff P).degree < (k : WithBot ℕ) := by
  by_cases h : P = 0
  · rw [h,diff,zero_comp,sub_zero,degree_zero]
    exact WithBot.bot_lt_coe k
  have lc : (P.comp (X+C 1)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C];decide),leadingCoeff_X_add_C,
      one_pow,mul_one]
  have nz : P.comp (X+C 1) ≠ 0 := leadingCoeff_ne_zero.mp (lc ▸ leadingCoeff_ne_zero.mpr h)
  have sameDeg : (P.comp (X+C 1)).degree = P.degree := by
    rw [degree_eq_natDegree nz,degree_eq_natDegree h,natDegree_comp,natDegree_X_add_C,Nat.mul_one]
  refine (degree_sub_lt sameDeg nz lc).trans_le ?_
  rw [sameDeg,degree_eq_natDegree h]
  rw [degree_eq_natDegree h] at deg
  exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp deg))

theorem weighted_zero {P H : R[X]} {z : R} (deg : P.degree < (k : WithBot ℕ))
    (mul : (X-C z)^k ∣ H) : applySeq (weighted z P) H = 0 := by
  induction k generalizing P H with
  | zero =>
    have zero : P = 0 := by
      ext i
      exact ((degree_lt_iff_coeff_zero P 0).mp deg i (Nat.zero_le _)).trans (coeff_zero _).symm
    rw [zero]
    change H.sum (fun j a => a * weighted z (0 : R[X]) j) = 0
    simp [sum_def,weighted]
  | succ k ih =>
    obtain ⟨G,rfl⟩ := mul
    rw [pow_succ',mul_assoc,shift,ih (smaller deg) (dvd_mul_right _ _),mul_zero]

theorem weighted_pair {P : R[X]} {H : ℤ[X]} {z : R} (deg : P.degree < (k : WithBot ℕ))
    (mul : (X-C z)^k ∣ H.map (Int.castRingHom R)) : pair (weighted z P) H = 0 := by
  rw [← apply_pair]
  exact weighted_zero deg mul

theorem internal_pair [CharZero R] {P : R[X]} {H : ℤ[X]} {z : R} {d : ℕ}
    (hd : 0 < d) (prim : IsPrimitiveRoot z d) (deg : P.degree < (k : WithBot ℕ))
    (div : phi d ^ k ∣ H) : pair (weighted z P) H = 0 := by
  apply weighted_pair deg
  have mul := map_dvd (mapRingHom (Int.castRingHom R)) div
  rw [map_pow] at mul
  apply Dvd.dvd.trans _ mul
  apply pow_dvd_pow_of_dvd
  change X-C z ∣ (cyclotomic d ℤ).map (Int.castRingHom R)
  rw [map_cyclotomic_int,dvd_iff_isRoot]
  exact (isRoot_cyclotomic_iff_charZero hd).mpr prim

end

end Interpolation
