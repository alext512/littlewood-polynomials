import Arithmetic.Reduce
import Arithmetic.PrimeMass

/-! Upper bounds for absolute cyclotomic resultants. It suffices to prove
the upper bound in the formula, which follows from explicit scalar
memberships and integrality of conjugate products. -/
namespace Arithmetic
open Finset Polynomial
open scoped ArithmeticFunction
noncomputable section

def crossNorm (d e : ℕ) := ∏ z ∈ primitiveRoots d ℂ, ‖eval z (cyclotomic e ℂ)‖

variable {d e p q : ℕ} {z : ℂ}

theorem eval_toC (P : ℤ[X]) (z : ℂ) : eval z (P.map toC) = aeval z P := by
  rw [eval_map,aeval_def]; rfl

theorem cyclo_eval (z : ℂ) (e : ℕ) :
    aeval z (cyclotomic e ℤ) = eval z (cyclotomic e ℂ) := by
  rw [← eval_toC,map_cyclotomic]

theorem cross_pos (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) : 0 < crossNorm d e := by
  apply prod_pos
  intro z hz
  letI : NeZero (e:ℂ) := ⟨by exact_mod_cast he.ne'⟩
  refine norm_pos_iff.mpr fun h => ?_
  exact hne (((mem_primitiveRoots hd).mp hz).unique (isRoot_cyclotomic_iff.mp h))

theorem cross_swap (hd : 0 < d) (he : 0 < e) : crossNorm d e = crossNorm e d := by
  rw [crossNorm,crossNorm,
    cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne'),
    cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp e he.ne')]
  simp only [eval_prod,eval_sub,eval_X,eval_C,norm_prod]
  rw [prod_comm]
  exact prod_congr rfl fun w _ => prod_congr rfl fun z _ => norm_sub_rev _ _

theorem ScalarIn.norm_upper (hd : 0 < d) (hp : 0 < p)
    (h : ScalarIn (cyclotomic d ℤ) (cyclotomic e ℤ) p) :
    crossNorm d e ≤ (p:ℝ)^d.totient := by
  obtain ⟨U,hU⟩ := scalar_iff.mp h
  have he (z : ℂ) (hz : IsPrimitiveRoot z d) :
      eval z (cyclotomic e ℂ) * aeval z U = (p:ℂ) := by
    have := (cyclo_dvd_iff hd hz _).mp hU
    rw [_root_.map_sub,map_natCast,map_mul,sub_eq_zero,cyclo_eval] at this
    exact this.symm
  have hn : ¬cyclotomic d ℤ ∣ U := by
    let z := Complex.exp (2 * Real.pi * Complex.I / d)
    have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [cyclo_dvd_iff hd hz]
    exact right_ne_zero_of_mul (by rw [he z hz]; exact_mod_cast hp.ne')
  have h0 : 0 ≤ crossNorm d e := prod_nonneg fun _ _ => norm_nonneg _
  refine (le_mul_of_one_le_right h0 (product_one_le hd hn)).trans_eq ?_
  rw [crossNorm,← prod_mul_distrib,← Complex.card_primitiveRoots,← prod_const]
  exact prod_congr rfl fun z hz => by
    rw [← norm_mul,he z ((mem_primitiveRoots hd).mp hz),Complex.norm_natCast]

theorem scalar_ratio (he : 0 < e) (h : d ∣ e) (hne : d ≠ e) :
    ScalarIn (cyclotomic d ℤ) (cyclotomic e ℤ)
      (if IsPrimePow (e/d) then (e/d).minFac else 1) := by
  have hr := Nat.mul_div_cancel' h
  have hp0 : e/d ≠ 1 := fun hh => hne (by simpa [hh] using hr)
  have hp := Nat.minFac_prime hp0
  have aux (q : ℕ) (hq : q.Prime) (hq' : q ∣ e/d) :
      ScalarIn (cyclotomic d ℤ) (cyclotomic e ℤ) q :=
    scalar_multiple he hq.one_lt ((Nat.mul_dvd_mul_left d hq').trans (dvd_of_eq hr))
  have hm := aux _ hp (Nat.minFac_dvd _)
  split_ifs with hpp
  · exact hm
  · rw [scalar_one_iff]
    by_contra hn
    apply hpp
    rw [isPrimePow_iff_unique_prime_dvd]
    refine ⟨_,⟨hp,Nat.minFac_dvd _⟩,?_⟩
    rintro q ⟨hq,hq'⟩
    by_contra hne'
    exact hn (hm.isCoprime (aux q hq hq') ((Nat.coprime_primes hp hq).mpr (Ne.symm hne')))

def downCost (d e : ℕ) : ℝ := if e ∣ d then Λ (d/e) else 0

theorem down_nonneg (d e : ℕ) : 0 ≤ downCost d e := by
  unfold downCost
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem log_cross_ratio (hd : 0 < d) (he : 0 < e) (h : d ∣ e) (hne : d ≠ e) :
    Real.log (crossNorm d e) ≤ (d.totient:ℝ) * downCost e d := by
  let p := if IsPrimePow (e/d) then (e/d).minFac else 1
  have hp : 0 < p := by unfold p; split; exact Nat.minFac_pos _; omega
  have hb := (scalar_ratio he h hne).norm_upper hd hp
  have hl := Real.log_le_log (cross_pos hd he hne) hb
  rw [Real.log_pow] at hl
  have heq : Real.log p = downCost e d := by
    simp only [downCost,if_pos h,ArithmeticFunction.vonMangoldt_apply,p]
    split <;> simp
  rwa [← heq]

theorem log_cross (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) :
    Real.log (crossNorm d e) ≤ downCost d e * e.totient + downCost e d * d.totient := by
  by_cases h : d ∣ e
  · exact (log_cross_ratio hd he h hne).trans (by
      rw [mul_comm]; exact le_add_of_nonneg_left (mul_nonneg (down_nonneg _ _) (by positivity)))
  by_cases h' : e ∣ d
  · rw [cross_swap hd he]
    exact (log_cross_ratio he hd h' hne.symm).trans (by
      rw [mul_comm]; exact le_add_of_nonneg_right (mul_nonneg (down_nonneg _ _) (by positivity)))
  have hb := (scalar_one_iff.mpr (coprime_incomparable hd he h h')).norm_upper hd (by decide)
  rw [Nat.cast_one,one_pow] at hb
  rw [downCost,downCost,if_neg h',if_neg h,zero_mul,zero_mul,add_zero]
  exact Real.log_nonpos (cross_pos hd he hne).le hb

end
end Arithmetic
