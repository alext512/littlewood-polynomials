import XII.PrimeScreen
import XII.Forcing
import Arithmetic.Symmetrize

/-! Degree, parity and the sign of the first nonzero reflected coefficient. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {σ : ℤ} {H : ℤ[X]}

theorem Littlewood.even (h : Littlewood n H) (hk : 0 < k) (ho : (X-1)^k ∣ H) : Even n := by
  have he := (dvd_pow_self _ hk.ne').trans ho
  rw [← C_1,dvd_iff_isRoot,IsRoot.def] at he
  have hu := eval_one_map modTwo H
  rw [odd_whole h.1 h.odd,he,_root_.map_zero] at hu
  simp only [ones,eval_finset_sum,eval_pow,eval_X,one_pow,sum_const,card_range,nsmul_eq_mul,
    mul_one] at hu
  exact even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff (ZMod 2) 2 n).mp hu)

theorem OrderEq.first (h : OrderEq k H) : eval 1 (hasseDeriv k H) ≠ 0 := by
  intro he
  apply h.2
  rw [← C_1,taylor_dvd_iff]
  intro j hj
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|hj
  · exact he
  have ho := h.1
  rw [← C_1,taylor_dvd_iff] at ho
  exact ho j hj

theorem OrderEq.reflection (h : OrderEq k H) (hg : H.natDegree < n)
    (hr : F167.reflects n σ H.coeff) : σ = (-1:ℤ)^k := by
  have ht := turn_extra (show H.natDegree ≤ n-1 by omega) h.1 (reverse_first k)
  have he : turn k (n-1) H = C ((-1:ℤ)^k * σ) * H := by
    ext i
    rw [turn_coeff,coeff_C_mul]
    by_cases hi : i < n
    · rw [revAt_le (by omega),hr _ hi,mul_assoc]
    have hv : revAt (n-1) i = i := by
      simp only [revAt,Function.Embedding.coeFn_mk,if_neg (by omega : ¬ i ≤ n-1)]
    rw [hv,coeff_eq_zero_of_natDegree_lt (by omega : H.natDegree < i),mul_zero,mul_zero]
  rw [he,← C_1,taylor_dvd_iff] at ht
  have hh := ht k (Nat.lt_succ_self _)
  rw [_root_.map_sub,C_mul',map_smul,smul_eq_C_mul,eval_sub,eval_mul,eval_C,sub_eq_zero] at hh
  have hw := mul_right_cancel₀ h.first (hh.trans (one_mul _).symm)
  apply mul_left_cancel₀ (by simp : (-1:ℤ)^k ≠ 0)
  rw [hw,← mul_pow,neg_mul_neg,one_mul,one_pow]

end
end XII
