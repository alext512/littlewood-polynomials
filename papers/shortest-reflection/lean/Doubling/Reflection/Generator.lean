import Reflection.Pairs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff

noncomputable section
open Finset Polynomial
namespace Reflection

def ones (l : ℕ) : (ZMod 3)[X] := ∑ i ∈ range l, X^i

theorem ones_coeff (l i : ℕ) : (ones l).coeff i = if i < l then 1 else 0 := by
  simp only [ones,finset_sum_coeff,coeff_X_pow,sum_ite_eq,mem_range]

theorem residue_polynomial {l : ℕ} (e : ∃ t : ℕ, l = 3^t) :
    (X-1 : (ZMod 3)[X])^(2*l-1) = (X^l-1)*ones l := by
  have pos : 0 < l := by obtain ⟨t,rfl⟩ := e; positivity
  have z : (X-1 : (ZMod 3)[X]) ≠ 0 := by simpa using
    (X_sub_C_ne_zero (1 : ZMod 3))
  have g : (X-1 : (ZMod 3)[X])^l = X^l-1 := by
    obtain ⟨t,rfl⟩ := e
    rw [sub_pow_char_pow _ _ t (p := 3),one_pow]
  apply mul_right_cancel₀ z
  rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*l),
    mul_assoc,ones,geom_sum_mul,← g, ← pow_add, two_mul]

theorem generator_coeff {l i : ℕ} (e : ∃ t : ℕ, l = 3^t) (hi : i < l) :
    ((X-1 : (ZMod 3)[X])^(2*l-1)).coeff i = -1 ∧
      ((X-1 : (ZMod 3)[X])^(2*l-1)).coeff (i+l) = 1 := by
  rw [residue_polynomial e,sub_mul,one_mul,coeff_sub,coeff_sub,coeff_X_pow_mul,
    coeff_X_pow_mul',ones_coeff,ones_coeff, if_neg (by omega : ¬ l ≤ i),
    if_pos hi,ones_coeff,if_neg (by omega : ¬ i+l < l)]
  simp

def coeffZ (l i : ℕ) := ((X-1 : ℤ[X])^(2*l-1)).coeff i

theorem reduce_coeff (l i : ℕ) :
    (coeffZ l i : ZMod 3) = ((X-1 : (ZMod 3)[X])^(2*l-1)).coeff i := by
  let f := Int.castRingHom (ZMod 3)
  change f (((X-1 : ℤ[X])^(2*l-1)).coeff i) = _
  rw [← coeff_map,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]

def generator (l : ℕ) (i : ℕ) : Coord := (6*coeffZ l i, 6*coeffZ l (i+l))

theorem common_direction {l : ℕ} (e : ∃ t : ℕ, l = 3^t) :
    ∀ i < l, Direction (generator l i) := by
  intro i hi
  obtain ⟨a,b⟩ := generator_coeff e hi
  have h : (3 : ℤ) ∣ coeffZ l i + 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_add,reduce_coeff,Int.cast_one,a,neg_add_cancel]
  have g : (3 : ℤ) ∣ coeffZ l (i+l) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [Int.cast_sub,reduce_coeff,Int.cast_one,b,sub_self]
  simp only [Direction,generator]
  omega

end Reflection
