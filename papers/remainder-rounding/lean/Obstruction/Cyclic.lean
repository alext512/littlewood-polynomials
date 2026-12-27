import Obstruction.Expansion
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

namespace Obstruction
open Finset

/-! The quotient step for an arbitrary prime. Congruences in ℤ[X]
are written as divisibility of differences by X^p - 1. -/

open Polynomial
noncomputable section

def period (p : ℕ) : ℤ[X] := X^p - 1
def red (p : ℕ) : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))

variable {p r s n : ℕ} {u : Word}

theorem reduce_zero (p : ℕ) (P : ℤ[X]) : red p P = 0 ↔ C (p:ℤ) ∣ P := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun Q : (ZMod p)[X] => Q.coeff i) h
    change (P.map (Int.castRingHom (ZMod p))).coeff i = (0 : (ZMod p)[X]).coeff i at e
    rw [coeff_map,coeff_zero] at e
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) p).mp e
  · intro h
    ext i
    change (P.map (Int.castRingHom (ZMod p))).coeff i = _
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h i)

theorem frob (hp : Nat.Prime p) : red p (D^p) = red p (period p) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  rw [D, period, map_pow, map_sub, map_sub, map_pow,
    sub_pow_char _ _ (p := p), map_one, one_pow]

theorem first_step (hp : Nat.Prime p) :
    ∃ V : ℤ[X], D^p = period p + C (p:ℤ) * (D * V) := by
  have h : C (p:ℤ) ∣ D^p - period p :=
    (reduce_zero _ _).mp (by rw [map_sub, frob hp, sub_self])
  obtain ⟨Q,hq⟩ := h
  have ez := congrArg (evalRingHom (1 : ℤ)) hq
  have a : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have eq : eval 1 Q = 0 := by
    simpa [period,D,hp.ne_zero,a] using ez.symm
  have d : D ∣ Q := by
    rw [D, ← C_1, dvd_iff_isRoot]
    exact eq
  obtain ⟨V,rfl⟩ := d
  exact ⟨V,by rw [← hq]; ring⟩

theorem iterate_step (hp : Nat.Prime p) (hr : 0 < r) (s : ℕ) :
    ∃ V : ℤ[X], period p ∣
      D^((p-1)*s+r) - C ((p:ℤ)^s) * (D^r * V) := by
  obtain ⟨A,hA⟩ := first_step hp
  induction s with
  | zero => exact ⟨1,by simp⟩
  | succ s ih =>
    obtain ⟨V,B,hB⟩ := ih
    let l := (p-1)*s+r-1
    have a : l + 1 = (p-1)*s+r := Nat.sub_add_cancel (by omega)
    have b : (p-1)*(s+1)+r = l+p := by rw [Nat.mul_succ]; have := hp.pos; omega
    have e : D^l * D = C ((p:ℤ)^s) * (D^r * V) + period p * B := by
      rw [← pow_succ, a]
      rw [← hB]
      ring
    refine ⟨V*A,D^l + C (p:ℤ)*A*B,?_⟩
    rw [b, pow_add, hA, pow_succ (p:ℤ), map_mul]
    calc
      _ = D^l * period p + C (p:ℤ) * A * (D^l * D) -
          C ((p:ℤ)^s) * C (p:ℤ) * (D^r * (V*A)) := by ring
      _ = _ := by rw [e]; ring

theorem Order.cyclic (hp : Nat.Prime p) (hr : 0 < r)
    (o : Order n u ((p-1)*s+r)) :
    ∃ V : ℤ[X], period p ∣ polynomial n u - C ((p:ℤ)^s) * (D^r * V) := by
  obtain ⟨V,B,hB⟩ := iterate_step hp hr s
  obtain ⟨P,hP⟩ := o.dvd
  refine ⟨V*P,B*P,?_⟩
  rw [hP, ← mul_assoc (period p), ← hB]
  ring

end

end Obstruction
