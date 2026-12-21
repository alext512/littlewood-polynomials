import Sw.Payment

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def unitsBelow (c : ℕ) := (range c).filter (Nat.Coprime c)
def packet (c : ℕ) : ℤ[X] := ∏ i ∈ unitsBelow c, (1-X^i)

variable {c e d p : ℕ} {z : ℂ}

theorem packet_at (hc : 0 < c) (hz : IsPrimitiveRoot z c) :
    aeval z (packet c) = (cyclotomic c ℂ).eval 1 := by
  haveI : NeZero c := ⟨hc.ne'⟩
  rw [packet,map_prod,cyclotomic_eq_prod_X_sub_primitiveRoots hz,eval_prod]
  apply prod_bij (fun i _ => z^i)
  · intro i hi
    exact (mem_primitiveRoots hc).mpr (hz.pow_of_coprime _ (mem_filter.mp hi).2.symm)
  · exact fun _ h _ k e => hz.pow_inj (mem_range.mp (mem_filter.mp h).1)
      (mem_range.mp (mem_filter.mp k).1) e
  · intro w hw
    obtain ⟨i,hi,e,h⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hc).mp hw)
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,e.symm⟩,h⟩
  · intro i _
    simp

theorem packet_power (c e : ℕ) :
    (X^e-1)^c.totient ∣ (packet c).comp (X^e) := by
  rw [packet,Polynomial.prod_comp,Nat.totient_eq_card_coprime,← unitsBelow,← prod_const]
  apply prod_dvd_prod_of_dvd
  intro i _
  rw [sub_comp,one_comp,pow_comp,X_comp]
  rw [← neg_sub ((X^e:ℤ[X])^i),dvd_neg]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X^e : ℤ[X]) 1 i

theorem packet_price (hd : 0 < d) (eq : d = e*c)
    (val : (cyclotomic c ℂ).eval 1 = p) :
    Pays d ((phi e)^c.totient) p := by
  apply Pays.weaken (G := (packet c).comp (X^e))
  · refine ⟨1,?_⟩
    have hz := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [mul_one,point hd hz,map_sub,aeval_comp,map_pow,aeval_X,
      packet_at (by nlinarith) (IsPrimitiveRoot.pow hd hz eq),val,aeval_C]
    simp
  · exact (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one e ℤ) _).trans (packet_power c e)

end
end Shortest.Frequency
