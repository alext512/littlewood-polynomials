import LeastLength.Compulsory
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas

namespace LeastLength
open Finset

/-! The two length sets use actual sign polynomials. Reduction mod 2
supplies (5) directly, without a multiplicity oracle. -/

open Polynomial
noncomputable section

def poly (n : ℕ) (s : ℕ → ℤ) := ∑ i ∈ range n, C (s i) * X^i
def Signs (n : ℕ) (s : ℕ → ℤ) := ∀ j < n, s j = 1 ∨ s j = -1
def AtLeast (k n : ℕ) (s : ℕ → ℤ) :=
  Signs n s ∧ (X - 1) ^ k ∣ poly n s
def Ordinary (k n : ℕ) := 0 < n ∧ ∃ s, AtLeast k n s
def Reflected (k n : ℕ) := 0 < n ∧ ∃ s, AtLeast k n s ∧
  ¬ (X - 1) ^ (k+1) ∣ poly n s ∧ ∀ j < n, s (n-1-j) = (-1 : ℤ)^k * s j

variable {k n : ℕ} {s : ℕ → ℤ}

theorem Reflected.ordinary (h : Reflected k n) : Ordinary k n := by
  obtain ⟨hn,t,ht,_⟩ := h
  exact ⟨hn,t,ht⟩

abbrev Bin := ZMod 2
def red : ℤ[X] →+* Bin[X] := mapRingHom (Int.castRingHom Bin)
def series (n : ℕ) := ∑ j ∈ range n, (X : Bin[X]) ^ j

theorem signs_reduce (h : Signs n s) : red (poly n s) = series n := by
  rw [poly, map_sum, series]
  apply sum_congr rfl
  intro i hi
  have one : -(1 : Bin) = 1 := by decide
  have a : (s i : Bin) = 1 := by
    rcases h i (mem_range.mp hi) with e|e <;> simp [e,one]
  rw [map_mul, map_pow]
  have c : red (C (s i)) = C (s i : Bin) := by simp [red]
  rw [c, a, map_one, one_mul]
  simp [red]

theorem series_dvd (h : AtLeast k n s) : ((X : Bin[X]) - 1)^k ∣ series n := by
  obtain ⟨P,eq⟩ := h.2
  rw [← signs_reduce h.1, eq, map_mul, map_pow, map_sub, map_one]
  have rx : red X = X := by simp [red]
  rw [rx]
  exact dvd_mul_right _ _

theorem frobenius (n : ℕ) :
    series n * (X - 1) = (X - 1) ^ twoPart n * series (n / twoPart n) ^ twoPart n := by
  rw [← mul_pow, mul_comm (X - 1), series, series, geom_sum_mul, geom_sum_mul,
    twoPart, sub_pow_char_pow _ _ _ (p := 2), one_pow, ← pow_mul,
    Nat.div_mul_cancel (Nat.ordProj_dvd n 2)]

theorem odd_quotient (hn : 0 < n) :
    (evalRingHom (1 : Bin)) (series (n / twoPart n)) ≠ 0 := by
  have h : ((n / twoPart n : ℕ) : Bin) ≠ 0 := by
    intro bad
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne' ((CharP.cast_eq_zero_iff Bin 2 _).mp bad)
  simpa [series] using h

theorem two_necessary (h : Ordinary k n) : k < twoPart n := by
  obtain ⟨hn,t,ht⟩ := h
  apply lt_of_not_ge
  intro ge
  obtain ⟨Q,hq⟩ := (pow_dvd_pow _ ge).trans (series_dvd ht)
  have he := frobenius n
  rw [hq, mul_assoc] at he
  have nz : (X : Bin[X]) - 1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : Bin)
  have ce := mul_left_cancel₀ (pow_ne_zero _ nz) he
  have ev := congrArg (evalRingHom (1 : Bin)) ce
  have zero : evalRingHom (1 : Bin) (X - 1) = 0 := by simp
  rw [map_mul, zero, mul_zero, map_pow] at ev
  exact (pow_ne_zero _ (odd_quotient hn)) ev.symm

theorem necessity (h : Ordinary k n) (odd : OddLaw k n) : Required k n :=
  ⟨two_necessary h,odd⟩

end

end LeastLength
