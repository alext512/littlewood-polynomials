import Arithmetic.BinaryOrder
import Arithmetic.Scalar

/-! A prime whose only component among the listed orders is itself.
The hypotheses will hold for every large prime on the full list. -/
namespace Arithmetic
open Polynomial Finset
noncomputable section

structure Lone (p : ℕ) (s : Finset ℕ) : Prop where
  prime : p.Prime
  odd : ¬2 ∣ p
  mem : p ∈ s
  only : ∀ d ∈ s, d.minFac = p → d = p

variable {m k n p d : ℕ} {s t : Finset ℕ} {G : ℤ[X]} {Q : F₂[X]}

theorem Lone.coprime (hp : Lone p s) (hs : Roster m k s) (hd : d ∈ s) (hne : d ≠ p) :
    IsCoprime (cyclotomic p ℤ) (cyclotomic d ℤ) :=
  scalar_cross hp.prime.isPrimePow (hs.primePow hd)
    (fun h => hne (hp.only d hd (h.symm.trans hp.prime.minFac_eq)))

theorem Lone.list (hp : Lone p s) (hs : Roster m k s) (ht : t ⊆ s) (hne : p ∉ t) :
    IsCoprime (cyclotomic p ℤ) (listPoly t) := by
  apply IsCoprime.prod_right
  exact fun d hd => hp.coprime hs (ht hd) (by rintro rfl; contradiction)

theorem Lone.co_matrix (hp : Lone p s) (hs : Roster m k s) :
    IsCoprime (cyclotomic p ℤ)
      (∏ d ∈ s.erase p, cyclotomic d ℤ ^ mult m k d) := by
  apply IsCoprime.prod_right
  exact fun d hd => (hp.coprime hs (mem_erase.mp hd).2 (mem_erase.mp hd).1).pow_right

theorem Lone.binary_reset (hp : Lone p s) (hs : Roster m k s)
    (hn : 0 < n) (hd : p ∣ n)
    (hq : ones F₂ n = (orderPoly m k).map modTwo * Q) : cyclotomic p F₂ ∣ Q := by
  have hh := hs.odd_prime hn hp.prime hp.odd hd (Dvd.intro Q hq.symm)
  rw [hq,hs.order,← mul_prod_erase _ _ hp.mem,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_pow,map_cyclotomic,Polynomial.map_sub,map_X,
    Polynomial.map_one,pow_succ,mul_left_comm,mul_assoc] at hh
  have hnz := ((cyclotomic.monic p F₂).pow (mult m k p)).ne_zero
  have hc := (hp.co_matrix hs).map (mapRingHom modTwo)
  rw [coe_mapRingHom,map_cyclotomic] at hc
  exact ((odd_prime_coprime hp.prime hp.odd).pow_right.mul_right hc).dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left hnz).mp hh)

theorem Lone.missing (hp : Lone p s) (hs : Roster m k s)
    (hn : ¬p ∣ n) (hq : (orderPoly m k).map modTwo ∣ ones F₂ n) : mult m k p = 0 := by
  have hm := hs.room.1
  apply Nat.eq_zero_of_not_pos
  intro he
  have hd := Polynomial.map_dvd modTwo (power_dvd_order (by omega)
    ((hs.room.order_le hs.bound).trans (by omega)) hp.prime.isPrimePow he)
  rw [map_cyclotomic] at hd
  exact hn (odd_cyclo_dvd hp.prime.pos hp.odd (hd.trans hq))

theorem Lone.scalar (hp : Lone p s) (hs : Roster m k s)
    (h : mult m k p = 0) :
    ScalarIn (cyclotomic p ℤ) (orderPoly m k) (p^(k/p.totient+1)) := by
  have he := (scalar_first_pow hp.prime.isPrimePow k).mul (scalar_one_iff.mpr (hp.co_matrix hs))
  rw [hp.prime.minFac_eq,mul_one] at he
  rw [hs.order,← mul_prod_erase _ _ hp.mem,h,pow_zero,one_mul]
  exact he

theorem Lone.parity_ne (hp : Lone p s) (hn : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G) :
    ¬cyclotomic p F₂ ∣ ((orderPoly m k)*G).map modTwo := by
  obtain ⟨Q,hq,hV⟩ := ha
  have he := Polynomial.map_dvd modTwo
    (show cyclotomic p ℤ ∣ listPoly s from dvd_prod_of_mem _ hp.mem)
  rw [map_cyclotomic] at he
  have hu := dvd_mul_of_dvd_right (he.trans hV) ((orderPoly m k).map modTwo)
  rw [mul_sub,← Polynomial.map_mul,← hq] at hu
  intro h
  exact hn (odd_cyclo_dvd hp.prime.pos hp.odd (by simpa using dvd_sub h hu))

theorem Lone.lower (hp : Lone p s) (hs : Roster m k s) (hn : ¬p ∣ n)
    (ha : Parity n (orderPoly m k) (listPoly s) G) :
    ∃ z : ℂ, IsPrimitiveRoot z p ∧ Real.exp (score k p) ≤ ‖aeval z (orderPoly m k * G)‖ := by
  let R := (∏ d ∈ s, cyclotomic d ℤ ^ mult m k d) * G
  have he : orderPoly m k * G = (X-1)^k * R := by rw [hs.order,mul_assoc]
  have hh : ¬cyclotomic p ℤ ∣ R := by
    intro hd
    apply hp.parity_ne hn ha
    rw [he,← map_cyclotomic p modTwo]
    exact Polynomial.map_dvd _ (dvd_mul_of_dvd_right hd _)
  obtain ⟨z,hz,hl⟩ := large_conjugate hp.prime.isPrimePow k hh
  exact ⟨z,hz,by rw [he,map_mul,_root_.map_pow,_root_.map_sub,aeval_X,map_one]; exact hl⟩

end
end Arithmetic
