import Sw.DeltaReflect
import Sw.DeltaExact

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem site_sum (hp : Nat.Prime v.1) (l : A.natDegree < n)
    (hi : i < idx v) (b : ℕ) :
    atSite n A v b i = (∑ z ∈ primitiveRoots (idx v) ℂ,
      value A b z * conj (z^i)) / (idx v:ℂ) := by
  let m := v.1^v.2
  have g : idx v = v.1*m := pow_succ' ..
  have h : 0 < m := pow_pos hp.pos _
  have pd := Nat.mul_pos hp.pos h
  rw [atSite,g,Fibers.synthesize hp (show m=v.1^v.2 from rfl) (g ▸ hi)]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_primitiveRoots pd).mp hz
  rw [←Fibers.keeps hp h e,Fibers.projected_moment hp h e,poly_recover l]
  rfl

theorem flip_readout (hp : Nat.Prime v.1) (l : A.natDegree < n)
    (lo : factor v^b ∣ A) (hi : i < idx v) (gi : i < n) (r : ℕ) :
    atSite n (flipAt (n-1) r A) v b i =
      (-1:ℂ)^r*(-1:ℂ)^b*conj (atSite n A v b ((n-1-i)%idx v)) := by
  have f : (flipAt (n-1) r A).natDegree < n := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_C,zero_add]
    exact lt_of_le_of_lt (mirror_len (Nat.le_sub_one_of_lt l)) (by omega)
  have pd := Nat.zero_lt_of_lt hi
  rw [site_sum hp f hi,site_sum hp l (Nat.mod_lt _ pd),map_div₀,map_natCast,
    ←mul_div_assoc,map_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  have h := (mem_primitiveRoots pd).mp hz
  have per : z^((n-1-i)%idx v) = z^(n-1-i) := by
    conv => rhs; rw [← Nat.mod_add_div (n-1-i) (idx v),pow_add,pow_mul,h.pow_eq_one,one_pow,mul_one]
  rw [flip_at pd h l lo,map_mul,starRingEnd_self_apply,
    per,round_trip h pd (show i ≤ n-1 by omega),map_pow]
  ring

end Adjustments

end
end Shortest.Frequency
