import Arithmetic.MissingScalar
import Arithmetic.QuotientRoot

/-! Exact root multiplicities at the divisors of the new length, and
the invertible binary component at a large missing prime. -/
namespace Arithmetic
open Polynomial Finset
open scoped Classical
noncomputable section

variable {m k n p t a : ℕ} {s : Finset ℕ} {G : ℤ[X]} {K : Type} [Field K]

theorem root_power (z : K) {P : K[X]} (hp : P ≠ 0) (b : ℕ) :
    rootMultiplicity z (P^b) = b * rootMultiplicity z P := by
  induction b with
  | zero =>
    rw [pow_zero,zero_mul]
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  | succ b ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp),ih,
      Nat.succ_mul]

theorem exact_binary_root [CharP K 2] (ht : ¬2 ∣ t) (hn : n = t * 2^a)
    {z : K} (hz : z^n = 1) :
    rootMultiplicity z (ones K n) + (if z = 1 then 1 else 0) = 2^a := by
  have ht' : (t:K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 2 t).mp ht
  have hp : (X^t-1:K[X]).Separable := by
    simpa using separable_X_pow_sub_C (1:K) ht' one_ne_zero
  have hh : (ones K n) * (X-1) = ((X:K[X])^t-1)^(2^a) := by
    rw [ones,geom_sum_mul,hn,pow_mul,sub_pow_char_pow,one_pow]
  have hu : ones K n * (X-1) ≠ 0 := by rw [hh]; exact pow_ne_zero _ hp.ne_zero
  have hr : IsRoot (X^t-1) z := by
    have he : (z^t-1)^(2^a) = 0 := by rw [sub_pow_char_pow,one_pow,← pow_mul,← hn,hz,sub_self]
    rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one]
    exact by_contra fun h => (pow_ne_zero _ h) he
  have he := rootMultiplicity_le_one_of_separable hp z
  have hl := (rootMultiplicity_pos hp.ne_zero).mpr hr
  have hh' : rootMultiplicity z (X-1) = if z = 1 then 1 else 0 := by
    rw [← C_1,rootMultiplicity_X_sub_C]
  rw [← hh',← rootMultiplicity_mul hu,hh,root_power _ hp.ne_zero,le_antisymm he hl,mul_one]

theorem odd_primitive_multiplicity [CharP K 2] (ht : ¬2 ∣ t) (hn : n = t * 2^a)
    (hp : 1 < p) (hd : p ∣ n) {z : K} (hz : IsPrimitiveRoot z p) :
    rootMultiplicity z (ones K n) = 2^a := by
  simpa only [if_neg (hz.ne_one hp),add_zero] using
    exact_binary_root ht hn ((hz.pow_eq_one_iff_dvd n).mpr hd)

theorem Lone.coprime_missing (hp : Lone p s) (hs : Roster m k s) (h : mult m k p = 0) :
    IsCoprime (cyclotomic p F₂) ((orderPoly m k).map modTwo) := by
  have hc := (hp.co_matrix hs).map (mapRingHom modTwo)
  rw [coe_mapRingHom,map_cyclotomic] at hc
  rw [hs.order,← mul_prod_erase _ _ hp.mem,h,pow_zero,one_mul,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one]
  exact (odd_prime_coprime hp.prime hp.odd).pow_right.mul_right hc

theorem Lone.binary_nonzero (hp : Lone p s) (hs : Roster m k s) (hn : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G) :
    mult m k p = 0 ∧ IsUnit (AdjoinRoot.mk (cyclotomic p F₂) ((orderPoly m k).map modTwo)) ∧
      AdjoinRoot.mk (cyclotomic p F₂) (G.map modTwo) ≠ 0 := by
  have h := hp.missing hs hn ha.dvd
  have he := (hp.coprime_missing hs h).map (AdjoinRoot.mk (cyclotomic p F₂))
  rw [AdjoinRoot.mk_self,isCoprime_zero_left] at he
  refine ⟨h,he,?_⟩
  intro hz
  apply hp.parity_ne hn ha
  rw [Polynomial.map_mul]
  exact dvd_mul_of_dvd_right (AdjoinRoot.mk_eq_zero.mp hz) _

end
end Arithmetic
