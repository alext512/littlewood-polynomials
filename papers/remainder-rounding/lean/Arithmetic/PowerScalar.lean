import Arithmetic.PowerWeight

/-! Division of the valuation by φ(d) yields one rational integer
simultaneously available at every conjugate. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d q m k : ℕ} {a : ℝ} {z : ℂ} {s : Finset ℕ} {P : ℤ[X]}

def ramScalar (d q : ℕ) := d.minFac ^ (q/d.totient+1)

theorem euclidean_associate (hd : IsPrimePow d) (hz : IsPrimitiveRoot z d) (q : ℕ) :
    AssociatedAt z ((1-z)^q)
      ((d.minFac:ℂ)^(q/d.totient)*(1-z)^(q%d.totient)) := by
  have he := ((prime_associate hd hz).symm.pow (q/d.totient)).mul
    (AssociatedAt.refl z ((1-z)^(q%d.totient)))
  rwa [← pow_mul,← pow_add,add_comm (d.totient * _),Nat.mod_add_div] at he

theorem scalar_of_associate (hd : IsPrimePow d) (hz : IsPrimitiveRoot z d)
    (h : AssociatedAt z (aeval z P) ((1-z)^q)) :
    ScalarIn (cyclotomic d ℤ) P (ramScalar d q) := by
  have hl : q ≤ d.totient*(q/d.totient+1) := by
    have := Nat.mod_add_div q d.totient
    have := Nat.mod_lt q (Nat.totient_pos.mpr hd.pos)
    rw [mul_add,mul_one]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  have he := (prime_associate hd hz).symm.pow (q/d.totient+1)
  rw [← pow_mul,hj,pow_add] at he
  obtain ⟨A,_,hA,_⟩ := h
  obtain ⟨B,_,hB,_⟩ := he
  refine scalar_iff.mpr ⟨A*(1-X)^j*B,(cyclo_dvd_iff hd.pos hz _).mpr ?_⟩
  rw [_root_.map_sub,map_natCast,_root_.map_mul,_root_.map_mul,_root_.map_mul,
    _root_.map_pow,_root_.map_sub,map_one,aeval_X,← mul_assoc,← mul_assoc,hA,hB,
    ramScalar,Nat.cast_pow,sub_self]

theorem precise_scalar (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : IsPrimePow d) (hn : d ∉ s) :
    ScalarIn (cyclotomic d ℤ) (pad m k s) (ramScalar d (valuationSum m k d s)) :=
  scalar_of_associate hd (Complex.isPrimitiveRoot_exp d hd.ne_zero)
    (pad_associate hm hk ha hs ht hd hn (Complex.isPrimitiveRoot_exp d hd.ne_zero))

end
end Arithmetic
