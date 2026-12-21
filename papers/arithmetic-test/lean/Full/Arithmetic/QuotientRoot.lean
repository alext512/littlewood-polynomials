import Arithmetic.Classes
import Mathlib.RingTheory.AdjoinRoot

/-! Literal quotient semantics of reversal, including the zero ring. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {s : Finset ℕ} {l : ℕ} {V G : ℤ[X]}

theorem root_isUnit (hs : ∀ i ∈ s, 0 < i) : IsUnit (AdjoinRoot.root (listPoly s)) := by
  let d := ∏ i ∈ s, i
  have hd : 0 < d := prod_pos hs
  have h : listPoly s ∣ X^d-1 := by
    refine (list_dvd_iff hs _).mpr ?_
    intro i hi z hz
    rw [_root_.map_sub,_root_.map_pow,aeval_X,map_one,sub_eq_zero]
    exact (hz.pow_eq_one_iff_dvd d).mpr (dvd_prod_of_mem id hi)
  have he := AdjoinRoot.mk_eq_zero.mpr h
  rw [_root_.map_sub,_root_.map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] at he
  exact (isUnit_pow_iff hd.ne').mp (he.symm ▸ isUnit_one)

theorem inverse_eval (u : (AdjoinRoot V)ˣ) (hu : (u : AdjoinRoot V) = AdjoinRoot.root V)
    (F : ℤ[X]) :
    AdjoinRoot.mk V F.reverse = AdjoinRoot.root V ^ F.natDegree *
      aeval (↑u⁻¹ : AdjoinRoot V) F := by
  letI : Invertible (↑u⁻¹ : AdjoinRoot V) := Units.invertible _
  have he := eval₂_reverse_mul_pow (algebraMap ℤ (AdjoinRoot V)) (↑u⁻¹ : AdjoinRoot V) F
  rw [invOf_units,inv_inv,hu,← aeval_def,AdjoinRoot.aeval_eq,← aeval_def] at he
  rw [← hu,← he,← mul_assoc,mul_comm _ (AdjoinRoot.mk _ _),mul_assoc,← mul_pow,
    u.mul_inv,one_pow,mul_one]

def rootUnit (hs : ∀ i ∈ s, 0 < i) : (AdjoinRoot (listPoly s))ˣ :=
  (root_isUnit hs).unit

theorem list_reverse_dvd (hs : ∀ i ∈ s, 0 < i) :
    listPoly s ∣ (listPoly s).reverse := by
  apply (list_dvd_iff hs _).mpr
  intro i hi z hz
  rw [eval_reverse (hz.ne_zero (hs i hi).ne'),
    (list_dvd_iff hs _).mp (dvd_refl _) i hi _ hz.inv,mul_zero]

theorem inverse_root (hs : ∀ i ∈ s, 0 < i) :
    eval₂ (algebraMap ℤ (AdjoinRoot (listPoly s))) (↑(rootUnit hs)⁻¹) (listPoly s) = 0 := by
  rw [← aeval_def,← ((root_isUnit hs).pow (listPoly s).natDegree).mul_right_inj,mul_zero,
    ← inverse_eval (rootUnit hs) rfl]
  exact AdjoinRoot.mk_eq_zero.mpr (list_reverse_dvd hs)

def reciprocal (hs : ∀ i ∈ s, 0 < i) : AdjoinRoot (listPoly s) →+* AdjoinRoot (listPoly s) :=
  AdjoinRoot.lift _ _ (inverse_root hs)

theorem reciprocal_mk (hs : ∀ i ∈ s, 0 < i) (F : ℤ[X]) :
    reciprocal hs (AdjoinRoot.mk (listPoly s) F) =
      aeval (↑(rootUnit hs)⁻¹ : AdjoinRoot (listPoly s)) F :=
  AdjoinRoot.lift_mk (inverse_root hs) _

theorem quotient_mirror_iff (hs : ∀ i ∈ s, 0 < i) :
    ClassMirror (listPoly s) G l ↔ AdjoinRoot.mk (listPoly s) G =
      AdjoinRoot.root (listPoly s)^l * reciprocal hs (AdjoinRoot.mk (listPoly s) G) := by
  rw [ClassMirror,← AdjoinRoot.mk_eq_zero,_root_.map_sub,map_mul,map_mul,_root_.map_pow,
    _root_.map_pow,AdjoinRoot.mk_X,sub_eq_zero,inverse_eval (rootUnit hs) rfl,
    mul_left_comm (AdjoinRoot.root _ ^ l),((root_isUnit hs).pow G.natDegree).mul_right_inj,
    reciprocal_mk]

theorem reciprocal_involutive (hs : ∀ i ∈ s, 0 < i) : Function.Involutive (reciprocal hs) := by
  let R := reciprocal hs
  let A := AdjoinRoot.mk (listPoly s)
  let u := rootUnit hs
  have hr : R (↑u) = ↑u⁻¹ := AdjoinRoot.lift_root (inverse_root hs)
  have he : R.comp (R.comp A) = A := by
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_int ((R.comp (R.comp A)).comp C) (A.comp C)) a
    · change R (R (AdjoinRoot.mk (listPoly s) X)) = AdjoinRoot.mk (listPoly s) X
      rw [AdjoinRoot.mk_X]
      change R (R (↑u)) = ↑u
      rw [hr]
      have h := congrArg R u.mul_inv
      rw [map_mul,hr,map_one] at h
      simpa only [inv_inv] using Units.eq_inv_of_mul_eq_one_left h
  intro x
  obtain ⟨F,rfl⟩ := AdjoinRoot.mk_surjective x
  exact DFunLike.congr_fun he F

end
end Arithmetic
