import Arithmetic.Necessity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.GeomSum

/-! Forced divisors use the binary polynomial at the length in question.
In particular the argument also applies after a shift of the class. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n d k : ℕ} {r : Bool} {a c : ℝ} {G V : ℤ[X]}

theorem odd_cyclo_dvd (hd : 0 < d) (ho : ¬2 ∣ d)
    (h : cyclotomic d (ZMod 2) ∣ ones (ZMod 2) n) : d ∣ n := by
  let L := AlgebraicClosure (ZMod 2)
  letI : NeZero (d : L) := ⟨mt (CharP.cast_eq_zero_iff L 2 d).mp ho⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (cyclotomic d L)
    (ne_of_gt (degree_cyclotomic_pos d L hd))
  have hp := isRoot_cyclotomic_iff.mp hz
  have he : cyclotomic d (ZMod 2) ∣ X^n - 1 := by
    rw [← geom_sum_mul]
    exact dvd_mul_of_dvd_left h _
  have hev := Polynomial.map_dvd (algebraMap (ZMod 2) L) he
  rw [map_cyclotomic,Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_one] at hev
  obtain ⟨Q,hQ⟩ := hev
  have heq := congrArg (eval z) hQ
  rw [eval_sub,eval_pow,eval_X,eval_one,eval_mul,show eval z (cyclotomic d L) = 0 from hz,
    zero_mul] at heq
  exact (hp.pow_eq_one_iff_dvd n).mp (sub_eq_zero.mp heq)

theorem power_dvd_order (hm : 0 < m) (hk : k ≤ 2 * block m) (hd : IsPrimePow d)
    (hb : 0 < mult m k d) : cyclotomic d ℤ ∣ orderPoly m k := by
  have h := mult_retained hm hk zero_lt_one le_rfl hd hb
  rw [orderPoly_retained hm hk zero_lt_one le_rfl]
  exact dvd_mul_of_dvd_right ((dvd_pow_self _ hb.ne').trans (dvd_prod_of_mem (fun i => cyclotomic i ℤ ^ mult m k i) h)) _

theorem required_divisor (hm : 0 < m) (hk : 0 < k) (hb : k ≤ 2 * block m)
    (hd : IsPrimePow d) (ho : ¬2 ∣ d) (hs : Real.log (2 * (block m : ℝ)) < score k d)
    (h : (orderPoly m k).map modTwo ∣ ones (ZMod 2) n) : d ∣ n := by
  have e := Polynomial.map_dvd modTwo (power_dvd_order hm hb hd ((mult_pos_iff hk hb).mpr hs))
  rw [map_cyclotomic] at e
  exact odd_cyclo_dvd hd.pos ho (e.trans h)

theorem Parity.required_divisor (hm : 0 < m) (hk : 0 < k) (hb : k ≤ 2 * block m)
    (h : Parity n (orderPoly m k) V G) (hd : IsPrimePow d) (ho : ¬2 ∣ d)
    (hs : Real.log (2 * (block m : ℝ)) < score k d) : d ∣ n :=
  Arithmetic.required_divisor hm hk hb hd ho hs h.dvd

theorem Box.required_divisor (hm : 0 < m) (hn : InBlock m n) (h : Box m n k r a c)
    (hd : IsPrimePow d) (ho : ¬2 ∣ d) (hs : Real.log (2 * (block m : ℝ)) < score k d) :
    d ∣ n := by
  obtain ⟨G,hG⟩ := h
  exact Parity.required_divisor hm hG.1 ((hG.strict_order hn.pos).le.trans hn.2.le)
    hG.2.2.1.1 hd ho hs

theorem AtLeast.required_divisor (hm : 0 < m) (hn : InBlock m n) (hk : 0 < k)
    (h : AtLeast n k r) (hd : IsPrimePow d) (ho : ¬2 ∣ d)
    (hs : Real.log (2 * (block m : ℝ)) < score k d) : d ∣ n := by
  have hb := (h.lt_length hn.pos).le.trans hn.2.le
  obtain ⟨f,hf,_⟩ := h
  apply Arithmetic.required_divisor hm hk hb hd ho hs
  rw [← signs_parity (signs_signs f)]
  exact Polynomial.map_dvd _ (orderPoly_dvd hm hn.2.le hb (signs_signs f) hf)

end
end Arithmetic
