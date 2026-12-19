import Interpolation.Parity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! The integral cyclotomic quotient. The single congruence will hold
at every primitive root because its modulus is the integer polynomial. -/

variable {q d : ℕ}

abbrev Modulus (q : ℕ) := Ideal.span ({phi q} : Set ℤ[X])
abbrev Res (q : ℕ) := ℤ[X] ⧸ Modulus q
def reduce (q : ℕ) : ℤ[X] →+* Res q := Ideal.Quotient.mk _
def root (q : ℕ) := reduce q X

theorem vanishing (q) (P : ℤ[X]) : reduce q P = 0 ↔ phi q ∣ P :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem same (q) (P Q : ℤ[X]) : reduce q P = reduce q Q ↔ phi q ∣ P-Q :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem onto (q) : Function.Surjective (reduce q) :=
  Ideal.Quotient.mk_surjective

theorem domain (hq : 0 < q) : IsDomain (Res q) := by
  apply (Ideal.Quotient.isDomain_iff_prime _).mpr
  exact (Ideal.span_singleton_prime (cyclotomic_ne_zero q ℤ)).mpr
    (cyclotomic.irreducible hq).prime

theorem characteristic (hq : 0 < q) : CharZero (Res q) := by
  constructor
  intro m n e
  have div : phi q ∣ (↑m - ↑n : ℤ[X]) := by
    rw [← vanishing q,map_sub,map_natCast,map_natCast,sub_eq_zero]
    exact e
  by_contra mn
  have l := natDegree_le_of_dvd div (sub_ne_zero.mpr (by exact_mod_cast mn))
  have top := natDegree_sub_le (m : ℤ[X]) (n : ℤ[X])
  have t := l.trans top
  rw [phi,natDegree_cyclotomic,natDegree_natCast,natDegree_natCast,max_self] at t
  exact (Nat.not_le_of_lt (Nat.totient_pos.mpr hq)) t

theorem hom_value {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (P : ℤ[X]) :
    f P = (P.map (Int.castRingHom R)).eval (f X) := by
  rw [eval_map]
  have sameHom : f = eval₂RingHom (Int.castRingHom R) (f X) := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [show C a = (a : ℤ[X]) by simp,map_intCast,map_intCast]
    · simp
  exact DFunLike.congr_fun sameHom P

theorem value (q d) : reduce q (phi d) = (cyclotomic d (Res q)).eval (root q) := by
  rw [hom_value,phi,map_cyclotomic_int,root]

theorem primitive (hq : 0 < q) : IsPrimitiveRoot (root q) q := by
  letI := domain hq
  letI := characteristic hq
  apply (isRoot_cyclotomic_iff_charZero hq).mp
  rw [Polynomial.IsRoot.def,← value,vanishing]

theorem at_primitive {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {z : R}
    (hq : 0 < q) (hz : IsPrimitiveRoot z q) {P Q : ℤ[X]} (h : phi q ∣ P-Q) :
    P.eval₂ (Int.castRingHom R) z = Q.eval₂ (Int.castRingHom R) z := by
  have zero : (phi q).eval₂ (Int.castRingHom R) z = 0 := by
    rw [eval₂_eq_eval_map,phi,map_cyclotomic_int]
    exact (isRoot_cyclotomic_iff_charZero hq).mpr hz
  have a : (P-Q).eval₂ (Int.castRingHom R) z = 0 := by
    obtain ⟨U,hU⟩ := h
    rw [hU,eval₂_mul,zero,zero_mul]
  rw [eval₂_sub,sub_eq_zero] at a
  exact a

end

end Interpolation
