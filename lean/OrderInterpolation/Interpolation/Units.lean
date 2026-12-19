import Interpolation.Roots

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! No coprimality oracle. In the cyclotomic quotient at q, compare
x^d−1 with x^g−1 for g=gcd(d,q). -/

theorem gcd_factor {R : Type*} [CommRing R] {x : R} {q : ℕ} (period : x^q=1) (d : ℕ) :
    x^d-1 ∣ x^(Nat.gcd d q)-1 := by
  let I := Ideal.span ({x^d-1} : Set R)
  let f := Ideal.Quotient.mk I
  have t : f (x^d-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [map_sub,map_pow,map_one,sub_eq_zero] at t
  have u : f x ^ q = 1 := by rw [← map_pow,period,map_one]
  have z : f (x^(Nat.gcd d q)-1) = 0 := by
    rw [map_sub,map_one,map_pow,pow_gcd_eq_one _ t u,sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp z)

variable {q d : ℕ}

theorem unit_value (hq : 0 < q) (hd : 0 < d) (hqd : ¬ q ∣ d) (hdq : ¬ d ∣ q) :
    IsUnit (reduce q (phi d)) := by
  letI := domain hq
  let g := Nat.gcd d q
  have small : g ∈ d.properDivisors := by
    have le := Nat.le_of_dvd hd (Nat.gcd_dvd_left d q)
    refine Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_left _ _,lt_of_le_of_ne le ?_⟩
    intro e
    exact hdq (e ▸ Nat.gcd_dvd_right d q)
  have nonzero : root q ^ g - 1 ≠ 0 := by
    intro e
    have dvd := ((primitive hq).pow_eq_one_iff_dvd g).mp (sub_eq_zero.mp e)
    exact hqd (dvd.trans (Nat.gcd_dvd_left d q))
  have fact : (X^g-1) * phi d ∣ (X^d-1 : ℤ[X]) :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ small
  have div := map_dvd (reduce q) fact
  rw [map_mul,map_sub,map_one,map_pow,map_sub,map_one,map_pow] at div
  obtain ⟨a,ha⟩ := div.trans (gcd_factor (primitive hq).pow_eq_one d)
  apply isUnit_of_dvd_one
  exact ⟨a,mul_left_cancel₀ nonzero (by rw [mul_one,← mul_assoc];exact ha)⟩

theorem coprime (hq : 0 < q) (hd : 0 < d) (hqd : ¬ q ∣ d) (hdq : ¬ d ∣ q) :
    IsCoprime (phi q) (phi d) := by
  obtain ⟨u,hu⟩ := isUnit_iff_dvd_one.mp (unit_value hq hd hqd hdq)
  obtain ⟨v,rfl⟩ := onto q u
  have sameVal : reduce q 1 = reduce q (phi d * v) := by
    rw [map_one,map_mul,hu]
  obtain ⟨w,hw⟩ := (same q _ _).mp sameVal
  exact ⟨w,v,by rw [mul_comm w,mul_comm v,← hw,sub_add_cancel]⟩

theorem by_prime {p l a b : ℕ} (hp : Nat.Prime p) (hl : Nat.Prime l) (ne : p ≠ l) :
    IsCoprime (phi (p^(a+1))) (phi (l^(b+1))) := by
  have sep {p l a b : ℕ} (h : Nat.Prime p) (g : Nat.Prime l) (n : p ≠ l) :
      ¬ p^(a+1) ∣ l^(b+1) := by
    intro div
    have pp : p ∣ p^(a+1) := by rw [pow_succ];exact dvd_mul_left _ _
    exact n ((Nat.prime_dvd_prime_iff_eq h g).mp (h.dvd_of_dvd_pow (pp.trans div)))
  exact coprime (Nat.pow_pos hp.pos) (Nat.pow_pos hl.pos) (sep hp hl ne) (sep hl hp ne.symm)

end

end Interpolation
