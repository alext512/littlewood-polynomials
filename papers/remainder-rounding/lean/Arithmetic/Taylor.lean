import Arithmetic.Norm
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas

/-! Divisibility by powers tested on all primitive complex roots. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {b d r : ℕ}

theorem taylor_dvd_iff {R : Type} [CommRing R] (z : R) (F : R[X]) :
    (X - C z)^b ∣ F ↔ ∀ r < b, eval z (hasseDeriv r F) = 0 := by
  simp_rw [← taylor_coeff]
  rw [← X_pow_dvd_iff]
  constructor
  · intro h
    have e := _root_.map_dvd (taylorAlgHom z) h
    rw [_root_.map_pow,_root_.map_sub,taylorAlgHom_apply,taylor_X,taylorAlgHom_apply,
      taylor_C,add_sub_cancel_right,taylorAlgHom_apply] at e
    exact e
  · intro h
    have e := _root_.map_dvd (taylorAlgHom (-z)) h
    rw [_root_.map_pow,taylorAlgHom_apply,taylor_X,map_neg,← sub_eq_add_neg,
      taylorAlgHom_apply,taylor_taylor,neg_add_cancel,taylor_zero] at e
    exact e

theorem cyclo_complex_dvd (hd : 0 < d) (F : ℂ[X]) :
    cyclotomic d ℂ ^ b ∣ F ↔
      ∀ z : ℂ, IsPrimitiveRoot z d → ∀ r < b, eval z (hasseDeriv r F) = 0 := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),← prod_pow]
  constructor
  · intro h z hz
    exact (taylor_dvd_iff z F).mp
      ((dvd_prod_of_mem _ ((mem_primitiveRoots hd).mpr hz)).trans h)
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro z _ w _ hne
      exact (pairwise_coprime_X_sub_C (Function.injective_id (α := ℂ)) hne).pow
    · intro z hz
      exact (taylor_dvd_iff z F).mpr (h z ((mem_primitiveRoots hd).mp hz))

theorem hasse_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (Q : R[X]) (r : ℕ) :
    hasseDeriv r (Q.map f) = (hasseDeriv r Q).map f := by
  ext i
  simp only [hasseDeriv_coeff,coeff_map,map_mul,map_natCast]

theorem cyclo_dvd_pow (hd : 0 < d) (Q : ℤ[X]) :
    cyclotomic d ℤ ^ b ∣ Q ↔
      ∀ z : ℂ, IsPrimitiveRoot z d → ∀ r < b, aeval z (hasseDeriv r Q) = 0 := by
  rw [← Polynomial.map_dvd_map (algebraMap ℤ ℂ) Int.cast_injective
    ((cyclotomic.monic d ℤ).pow b),Polynomial.map_pow,map_cyclotomic,cyclo_complex_dvd hd]
  simp_rw [hasse_map, eval_map, aeval_def]

theorem hasse_mul_flat {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (z : A) (F Q : R[X]) (h : ∀ i < r, aeval z (hasseDeriv i Q) = 0) :
    aeval z (hasseDeriv r (F * Q)) = aeval z F * aeval z (hasseDeriv r Q) := by
  rw [hasseDeriv_mul,map_sum,sum_eq_single_of_mem (0,r) (by simp)]
  · simp
  · rintro ⟨i,j⟩ hij hn
    simp only [mem_antidiagonal] at hij
    have hj : j < r := by
      by_contra! h'
      exact hn (Prod.ext (by simp; omega) (by simp; omega))
    rw [map_mul,h j hj,mul_zero]

end
end Arithmetic
