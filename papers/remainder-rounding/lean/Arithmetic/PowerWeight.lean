import Arithmetic.PowerAssociates
import Arithmetic.Pad
import Arithmetic.Resultant

/-! The exact exponent of the ramified factor and the associate
of the product with the order d omitted. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d e m k : ℕ} {a : ℝ} {z : ℂ} {s : Finset ℕ}

def ramification (d e : ℕ) :=
  if d.minFac = e.minFac then if e < d then e.totient else d.totient else 0

def valuationSum (m k d : ℕ) (s : Finset ℕ) :=
  k + ∑ e ∈ s, ramification d e * (mult m k e + 1)

theorem ramification_le (hd : IsPrimePow d) (he : IsPrimePow e) :
    ramification d e ≤ d.totient := by
  unfold ramification
  split_ifs with hp h
  · obtain ⟨p,i,hp',rfl⟩ := power_cases hd
    obtain ⟨q,j,hq',rfl⟩ := power_cases he
    rw [minFac_pow_succ hp',minFac_pow_succ hq'] at hp
    subst q
    exact Nat.le_of_dvd (Nat.totient_pos.mpr hd.pos)
      (Nat.totient_dvd_of_dvd (pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right hp'.one_lt).mp h).le))
  · exact le_rfl
  · exact Nat.zero_le _

theorem factor_associate (hd : IsPrimePow d) (he : IsPrimePow e) (hne : d ≠ e)
    (hz : IsPrimitiveRoot z d) :
    AssociatedAt z (aeval z (cyclotomic e ℤ)) ((1-z)^ramification d e) := by
  unfold ramification
  by_cases hp : d.minFac = e.minFac
  · rw [if_pos hp,cyclo_eval]
    obtain ⟨p,i,hp',rfl⟩ := power_cases hd
    obtain ⟨q,j,hq',rfl⟩ := power_cases he
    rw [minFac_pow_succ hp',minFac_pow_succ hq'] at hp
    subst q
    split_ifs with h
    · exact lower_associate hp' ((Nat.pow_lt_pow_iff_right hp'.one_lt).mp h) (by omega) hz
    · have hlt : p^(i+1) < p^(j+1) := by omega
      rw [higher_eval hp' ((Nat.pow_lt_pow_iff_right hp'.one_lt).mp hlt) hz]
      simpa only [minFac_pow_succ hp'] using prime_associate hd hz
  · rw [if_neg hp,pow_zero]
    obtain ⟨U,hU⟩ := scalar_iff.mp (scalar_one_iff.mpr (scalar_cross hd he hp))
    rw [cyclo_dvd_iff hd.pos hz,_root_.map_sub,map_natCast,_root_.map_mul,
      Nat.cast_one,sub_eq_zero] at hU
    exact ⟨U,cyclotomic e ℤ,hU.symm,one_mul _⟩

theorem pad_associate (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : IsPrimePow d)
    (hn : d ∉ s) (hz : IsPrimitiveRoot z d) :
    AssociatedAt z (aeval z (pad m k s)) ((1-z)^valuationSum m k d s) := by
  rw [pad_eq hm hk ha hs ht,_root_.map_mul,_root_.map_pow,_root_.map_sub,aeval_X,map_one,
    productPoly,_root_.map_prod,valuationSum,pow_add,← prod_pow_eq_pow_sum]
  apply AssociatedAt.mul
  · rw [← neg_sub]
    exact (AssociatedAt.neg z (1-z)).pow k
  · apply AssociatedAt.prod
    intro e he
    rw [_root_.map_pow,pow_mul]
    exact (factor_associate hd (powers_primePow (ht he))
      (show d ≠ e from fun h => hn (h ▸ he)) hz).pow _

end
end Arithmetic
