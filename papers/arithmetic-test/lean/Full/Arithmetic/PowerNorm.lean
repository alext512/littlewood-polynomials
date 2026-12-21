import Arithmetic.PowerScalar

/-! Evaluation of the full product, with conjugacy transferred
by divisibility by the minimal polynomial. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d q m k : ℕ} {a : ℝ} {z : ℂ} {s : Finset ℕ} {P Q U : ℤ[X]}

def evalNorm (d : ℕ) (P : ℤ[X]) := ∏ z ∈ primitiveRoots d ℂ, ‖aeval z P‖

theorem evalNorm_le (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hq : aeval z Q ≠ 0)
    (hu : aeval z P * aeval z U = aeval z Q) : evalNorm d P ≤ evalNorm d Q := by
  have hn : ¬cyclotomic d ℤ ∣ U := by
    rw [cyclo_dvd_iff hd hz]
    exact right_ne_zero_of_mul (hu ▸ hq)
  have he : cyclotomic d ℤ ∣ P*U - Q := by
    rw [cyclo_dvd_iff hd hz,_root_.map_sub,_root_.map_mul,hu,sub_self]
  refine (le_mul_of_one_le_right (show 0 ≤ evalNorm d P from
    prod_nonneg fun _ _ => norm_nonneg _) (product_one_le hd hn)).trans_eq ?_
  rw [evalNorm,← prod_mul_distrib]
  apply prod_congr rfl
  intro w hw
  have ht := (cyclo_dvd_iff hd ((mem_primitiveRoots hd).mp hw) _).mp he
  rw [_root_.map_sub,_root_.map_mul,sub_eq_zero] at ht
  rw [← norm_mul,ht]

theorem evalNorm_associated (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hq : aeval z Q ≠ 0)
    (h : AssociatedAt z (aeval z P) (aeval z Q)) : evalNorm d P = evalNorm d Q := by
  obtain ⟨A,B,h1,h2⟩ := h
  have hp := left_ne_zero_of_mul (show aeval z P * aeval z A ≠ 0 by rwa [h1])
  exact (evalNorm_le hd hz hq h1).antisymm (evalNorm_le hd hz hp h2)

theorem evalNorm_power (hd : IsPrimePow d) (hz : IsPrimitiveRoot z d)
    (h : AssociatedAt z (aeval z P) ((1-z)^q)) : evalNorm d P = (d.minFac:ℝ)^q := by
  have hh : aeval z ((1-X:ℤ[X])^q) = (1-z)^q := by simp
  rw [← hh] at h
  have he : aeval z ((1-X:ℤ[X])^q) ≠ 0 := by
    rw [hh]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hz.ne_one hd.one_lt).symm)
  rw [evalNorm_associated hd.pos hz he h,evalNorm]
  simp only [_root_.map_pow,_root_.map_sub,map_one,aeval_X,norm_pow,
    norm_sub_rev (1:ℂ),prod_pow,one_minus_product hd]

theorem pad_norm (hm : Room m) (hk : k ≤ cap m) (ha : Allowed m a)
    (hs : retained m k a ⊆ s) (ht : s ⊆ extra m k) (hd : IsPrimePow d) (hn : d ∉ s) :
    evalNorm d (pad m k s) = (d.minFac:ℝ)^valuationSum m k d s :=
  evalNorm_power hd (Complex.isPrimitiveRoot_exp d hd.ne_zero)
    (pad_associate hm hk ha hs ht hd hn (Complex.isPrimitiveRoot_exp d hd.ne_zero))

end
end Arithmetic
