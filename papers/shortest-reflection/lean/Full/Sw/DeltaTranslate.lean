import Sw.DeltaValue

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Adjustments
open Symmetry Spectrum Factors
open scoped ComplexConjugate
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {z : ℂ}

theorem sum_form (l : A.natDegree < n) (b : ℕ) (z : ℂ) :
    value A b z = ∑ i ∈ range n, (A.coeff i:ℂ)*((i:ℂ)^b*z^i) := by
  rw [signal_val,act_range _ _ _ l]
  refine sum_congr rfl fun i _ => ?_
  rw [zero_add,wave]

theorem translated (l : A.natDegree < n) (a : ℂ)
    (low : ∀ i < b, value A i z = 0) :
    ∑ i ∈ range n, (A.coeff i:ℂ)*(((i:ℂ)+a)^b*z^i) = value A b z := by
  simp only [add_pow,sum_mul,mul_sum]
  rw [sum_comm]
  have f (i : ℕ) :
      ∑ j ∈ range n, (A.coeff j:ℂ)*((j:ℂ)^i*a^(b-i)*b.choose i*z^j) =
        value A i z * a^(b-i) * b.choose i := by
    rw [sum_form l,sum_mul,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [f]
  rw [sum_range_succ,sum_eq_zero (s:=range b),zero_add,Nat.sub_self,pow_zero,
    Nat.choose_self,Nat.cast_one,mul_one,mul_one]
  intro i hi
  rw [low i (mem_range.mp hi),zero_mul,zero_mul]

theorem val_conj (A : ℤ[X]) (k : ℕ) (z : ℂ) :
    value A k (conj z) = conj (value A k z) := by
  rw [sum_form (Nat.lt_succ_self _),sum_form (Nat.lt_succ_self _)]
  simp only [map_sum,map_mul,map_pow,map_intCast,map_natCast]

theorem round_trip (h : IsPrimitiveRoot z d) (pd : 0 < d) {x y : ℕ}
    (l : x ≤ y) : z^(y-x) = z^y * (conj z)^x := by
  have inv : z*conj z = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm'_eq_one pd.ne']; norm_num
  conv => rhs; rw [←Nat.sub_add_cancel l,pow_add,mul_assoc,←mul_pow,inv,one_pow,mul_one]

end Adjustments

end
end Shortest.Frequency
