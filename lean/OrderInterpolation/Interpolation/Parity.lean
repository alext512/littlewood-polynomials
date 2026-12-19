import Interpolation.Dyadic

namespace Interpolation
open Finset

open Polynomial

noncomputable section

def phi (d : ℕ) : ℤ[X] := cyclotomic d ℤ
def J (n : ℕ) : ℤ[X] := ∑ j ∈ range n, X^j
def red : ℤ[X] →+* Binary[X] := mapRingHom (Int.castRingHom Binary)

theorem red_phi (d) : red (phi d) = cyclotomic d Binary :=
  map_cyclotomic_int _ _

theorem red_J (n) : red (J n) = ∑ j ∈ range n, X^j := by
  simp [J,red]

theorem red_zero (P : ℤ[X]) : red P = 0 ↔ (2 : ℤ[X]) ∣ P := by
  rw [← show C (2 : ℤ) = (2 : ℤ[X]) by simp, C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have e := congrArg (fun Q : Binary[X] => Q.coeff i) h
    change (P.map (Int.castRingHom Binary)).coeff i = (0 : Binary[X]).coeff i at e
    rw [coeff_map,coeff_zero] at e
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) 2).mp e
  · intro h
    ext i
    change (P.map (Int.castRingHom Binary)).coeff i = _
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by simpa using h i)

theorem red_eq (P Q : ℤ[X]) : red P = red Q ↔ (2 : ℤ[X]) ∣ P-Q := by
  rw [← red_zero,map_sub,sub_eq_zero]

theorem red_surjective : Function.Surjective red :=
  map_surjective _ (ZMod.ringHom_surjective _)

structure Plan where
  t : ℕ
  m : ℕ
  odd : ¬ 2 ∣ m
  top : ℕ
  a : ℕ → ℕ

namespace Plan

variable (S : Plan)

def n := 2^S.t * S.m

def Q := ∏ h ∈ S.m.divisors, ∏ i ∈ range (S.top+1),
  phi (2^i*h)^S.a (2^i*h)

def weight (h : ℕ) := ∑ i ∈ range (S.top+1), Nat.totient (2^i) * S.a (2^i*h)

def Fits : Prop :=
  ∀ h ∈ S.m.divisors, S.weight h + (if h = 1 then 1 else 0) ≤ 2^S.t

theorem has_one : 1 ∈ S.m.divisors := Nat.one_mem_divisors.mpr (odd_pos S.odd).ne'

theorem red_Q : red S.Q = ∏ h ∈ S.m.divisors, cyclotomic h Binary ^ S.weight h := by
  rw [Q,map_prod]
  apply prod_congr rfl
  intro h hh
  rw [map_prod,weight,← prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [map_pow,red_phi,power_two (odd_of_factor S.odd hh),pow_mul]

theorem full :
    red (J S.n) * (X-1) = ∏ h ∈ S.m.divisors, cyclotomic h Binary ^ (2^S.t) := by
  rw [red_J,geom_sum_mul,prod_pow,prod_cyclotomic_eq_X_pow_sub_one (odd_pos S.odd),
    sub_pow_char_pow _ _ S.t (p:=2),one_pow,← pow_mul,Nat.mul_comm,n]

theorem allowance : red S.Q * (X-1) =
    ∏ h ∈ S.m.divisors, cyclotomic h Binary ^
      (S.weight h + (if h=1 then 1 else 0)) := by
  have one : (∏ h ∈ S.m.divisors, cyclotomic h Binary ^ (if h=1 then 1 else 0 : ℕ)) = X-1 := by
    rw [prod_eq_single_of_mem 1 S.has_one]
    · simp
    · intro h _ ne
      simp [ne]
  simp only [pow_add,prod_mul_distrib,red_Q,one]

theorem parity (ok : S.Fits) : red S.Q ∣ red (J S.n) := by
  have ne : (X-1 : Binary[X]) ≠ 0 := by
    rw [← cyclotomic_one]
    exact cyclotomic_ne_zero _ _
  have div : red S.Q * (X-1) ∣ red (J S.n) * (X-1) := by
    rw [S.allowance,S.full]
    exact prod_dvd_prod_of_dvd _ _ (fun h hh => pow_dvd_pow _ (ok h hh))
  obtain ⟨U,hU⟩ := div
  exact ⟨U,mul_right_cancel₀ ne (by rw [hU,mul_right_comm])⟩

theorem lift (ok : S.Fits) : ∃ H : ℤ[X], S.Q ∣ H ∧ (2 : ℤ[X]) ∣ H - J S.n := by
  obtain ⟨V,hV⟩ := S.parity ok
  obtain ⟨U,rfl⟩ := red_surjective V
  exact ⟨S.Q * U,dvd_mul_right _ _,(red_eq _ _).mp (by rw [map_mul,hV])⟩

end Plan
end

end Interpolation
