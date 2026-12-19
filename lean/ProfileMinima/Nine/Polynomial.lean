import Nine.Rows
import Mathlib.Algebra.Polynomial.Div

namespace Nine
open Finset

/-! The cyclic condition in (4), stated in the original integer polynomial ring.
A row is the canonical representative of degree less than nine. -/

open Polynomial
noncomputable section

def encode (x : Vec) : ℤ[X] := ∑ i : Fin 9, Polynomial.C (x i) * X^i.val
def period : ℤ[X] := X^9-1
def factor : ℤ[X] := X-1

def Condition (k : ℕ) (x : Vec) : Prop :=
  ∃ G : ℤ[X], period ∣ encode x - factor^k*G

theorem monic_period : period.Monic := by
  simpa [period] using monic_X_pow_sub_C (1:ℤ) (by decide : (9:ℕ) ≠ 0)

theorem deg_period : period.degree = ((9:ℕ) : WithBot ℕ) := by
  simpa [period] using degree_X_pow_sub_C (by decide : (0:ℕ) < 9) (1:ℤ)

theorem encode_degree (x : Vec) : (encode x).degree < period.degree := by
  rw [deg_period,encode]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe 9)).mpr
  intro i _
  have s : (Polynomial.C (x i) : ℤ[X]).degree ≤ 0 := degree_C_le
  refine lt_of_le_of_lt ((degree_mul_le _ _).trans ((add_le_add_right s _).trans_eq (zero_add _))) ?_
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr i.isLt

theorem encode_coeff (x : Vec) (i : Fin 9) : (encode x).coeff i.val = x i := by
  rw [encode,finset_sum_coeff,sum_eq_single_of_mem i (mem_univ i),coeff_C_mul_X_pow,if_pos rfl]
  intro j _ h
  rw [coeff_C_mul_X_pow,if_neg (fun e => h (Fin.ext e.symm))]

theorem unique_mod {x y : Vec} (e : period ∣ encode x - encode y) : x = y := by
  have t := modByMonic_eq_of_dvd_sub monic_period e
  rw [(modByMonic_eq_self_iff monic_period).mpr (encode_degree _),
      (modByMonic_eq_self_iff monic_period).mpr (encode_degree _)] at t
  funext i
  rw [← encode_coeff x i,t,encode_coeff]

theorem polynomial_row (G : ℤ[X]) : ∃ v, period ∣ G - encode v := by
  let R := G %ₘ period
  let v : Vec := fun i => R.coeff i.val
  have a : R.degree < period.degree := degree_modByMonic_lt _ monic_period
  have e : encode v = R := by
    ext j
    rcases lt_or_ge j 9 with h|h
    · exact encode_coeff v ⟨j,h⟩
    · have l : period.degree ≤ j := deg_period.trans_le (WithBot.coe_le_coe.mpr h)
      rw [coeff_eq_zero_of_degree_lt ((encode_degree v).trans_le l),
        coeff_eq_zero_of_degree_lt (a.trans_le l)]
  refine ⟨v,?_⟩
  rw [e,show R = _ from modByMonic_eq_sub_mul_div G monic_period,sub_sub_cancel]
  exact dvd_mul_right _ _

set_option maxHeartbeats 1200000 in
theorem multiply_diff (v : Vec) : period ∣ factor * encode v - encode (diff v) := by
  refine ⟨Polynomial.C (v 8),?_⟩
  simp [encode,factor,diff,period,Fin.sum_univ_succ]
  ring

theorem power_diff (v : Vec) (k : ℕ) : period ∣ factor^k * encode v - encode (delta k v) := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    have t := dvd_add (dvd_mul_of_dvd_right ih factor) (multiply_diff (delta k v))
    rwa [mul_sub,sub_add_sub_cancel,← mul_assoc,← pow_succ'] at t

theorem condition_iff (k : ℕ) (x : Vec) : Condition k x ↔ Cyclic k x := by
  constructor
  · rintro ⟨G,h⟩
    obtain ⟨v,d⟩ := polynomial_row G
    have a := dvd_add h (dvd_mul_of_dvd_right d (factor^k))
    rw [mul_sub,sub_add_sub_cancel] at a
    have b := dvd_add a (power_diff v k)
    rw [sub_add_sub_cancel] at b
    exact ⟨v,(unique_mod b).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨encode v,?_⟩
    rw [← neg_sub,dvd_neg]
    exact power_diff _ _

end

end Nine
