import Interpolation.Roots

namespace Interpolation
open Finset

open Polynomial

noncomputable section

/-! Local divisibility at a prime power, using actual roots rather
than an abstract association or a valuation bound. -/

variable {p a i : ℕ}

theorem iterate_power {R : Type*} [Monoid R] {x : R} {n : ℕ} (h : x = x^n) (j : ℕ) :
    x = x^(n^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul,← ih]
    exact h

theorem difference {R : Type*} [CommRing R] {x y : R}
    (period : x^(p^a) = 1) {j : ℕ} (hy : y = x^(p*j)) : x-y ∣ 1-x := by
  let I := Ideal.span ({x-y} : Set R)
  let f := Ideal.Quotient.mk I
  have t : f x = f y := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  rw [hy,map_pow] at t
  have u := iterate_power t a
  rw [mul_pow,pow_mul,← map_pow,period,map_one,one_pow] at u
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (show f 1 = f x by rw [map_one,u]))

theorem lower_power {R : Type*} [CommRing R] [IsDomain R] {x y : R}
    (hp : Nat.Prime p) (h : IsPrimitiveRoot x (p^a)) (hi : i < a)
    (hy : IsPrimitiveRoot y (p^i)) : ∃ j, y = x^(p*j) := by
  have pi : 0 < p^i := Nat.pow_pos hp.pos
  haveI : NeZero (p^i) := ⟨pi.ne'⟩
  have e : p^a = p^(a-i)*p^i := by rw [← pow_add,Nat.sub_add_cancel hi.le]
  obtain ⟨k,_,v⟩ := (h.pow (Nat.pow_pos hp.pos) e).eq_pow_of_pow_eq_one hy.pow_eq_one
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show a-i ≠ 0 by omega)
  rw [hl,pow_succ',← pow_mul,mul_assoc] at v
  exact ⟨_,v.symm⟩

theorem lower {R : Type*} [CommRing R] [IsDomain R] {x : R}
    (hp : Nat.Prime p) (h : IsPrimitiveRoot x (p^a)) (hi : i < a) :
    (cyclotomic (p^i) R).eval x ∣ (1-x) ^ Nat.totient (p^i) := by
  have pi : 0 < p^i := Nat.pow_pos hp.pos
  have e : p^a = p^(a-i)*p^i := by rw [← pow_add,Nat.sub_add_cancel hi.le]
  have z := h.pow (Nat.pow_pos hp.pos) e
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots z,eval_prod,← z.card_primitiveRoots,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro y hy
  rw [eval_sub,eval_X,eval_C]
  obtain ⟨j,hj⟩ := lower_power hp h hi ((mem_primitiveRoots pi).mp hy)
  exact difference h.pow_eq_one hj

theorem prime_value {R : Type*} [CommRing R] [IsDomain R] {x : R} (hp : Nat.Prime p)
    (h : IsPrimitiveRoot x (p^(a+1))) :
    (1-x) ^ Nat.totient (p^(a+1)) ∣ (p : R) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have pq : 0 < p^(a+1) := Nat.pow_pos hp.pos
  letI : NeZero (p^(a+1)) := ⟨pq.ne'⟩
  rw [← eval_one_cyclotomic_prime_pow a,cyclotomic_eq_prod_X_sub_primitiveRoots h,eval_prod,
      ← h.card_primitiveRoots,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro y hy
  obtain ⟨j,_,rfl⟩ := h.eq_pow_of_pow_eq_one ((mem_primitiveRoots pq).mp hy).pow_eq_one
  rw [eval_sub,eval_X,eval_C]
  have eq := sub_one_dvd_pow_sub_one x j
  rw [← neg_sub x 1,← neg_sub (x^j) 1]
  obtain ⟨v,hv⟩ := eq
  exact ⟨v,by rw [hv,neg_mul]⟩

end

end Interpolation
