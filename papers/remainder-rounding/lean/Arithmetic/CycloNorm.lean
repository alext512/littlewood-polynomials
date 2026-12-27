import Arithmetic.Resultant
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! The matching lower bound in the cyclotomic resultant formula.
Reduction in characteristic p gives the missing integer multiple. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d e p : ℕ}

theorem cyclo_mod_prime (hp : p.Prime) (d j : ℕ) :
    cyclotomic d (ZMod p) ∣ cyclotomic (d*p^j) (ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← Nat.mul_assoc]
    by_cases h : p ∣ d*p^j
    · rw [cyclotomic_mul_prime_dvd_eq_pow _ h]
      exact ih.trans (dvd_pow_self _ hp.ne_zero)
    · rw [cyclotomic_mul_prime_eq_pow_of_not_dvd _ h]
      exact ih.trans (dvd_pow_self _ (by have := hp.two_le; omega))

theorem cyclo_multiple (hp : p.Prime) (d j : ℕ) :
    ∃ U : ℤ[X], cyclotomic (d*p^j) ℤ %ₘ cyclotomic d ℤ = C (p:ℤ) * U := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom (ZMod p) _ = _
  rw [← coeff_map,map_modByMonic _ (cyclotomic.monic d ℤ),map_cyclotomic,map_cyclotomic,
    (modByMonic_eq_zero_iff_dvd (cyclotomic.monic d (ZMod p))).mpr
      (cyclo_mod_prime hp d j),coeff_zero]

theorem cross_ge_one (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) : 1 ≤ crossNorm d e := by
  have hn : ¬cyclotomic d ℤ ∣ cyclotomic e ℤ := by
    intro h
    let z := Complex.exp (2 * Real.pi * Complex.I / d)
    have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
    have hh := (cyclo_dvd_iff hd hz _).mp h
    rw [cyclo_eval] at hh
    letI : NeZero (e:ℂ) := ⟨by exact_mod_cast he.ne'⟩
    exact hne (hz.unique (isRoot_cyclotomic_iff.mp hh))
  simpa only [crossNorm,cyclo_eval] using product_one_le hd hn

theorem cross_lower (hp : p.Prime) (hd : 0 < d) (j : ℕ) (hne : d ≠ d*p^j) :
    (p:ℝ)^d.totient ≤ crossNorm d (d*p^j) := by
  obtain ⟨U,hU⟩ := cyclo_multiple hp d j
  have hev (z : ℂ) (hz : IsPrimitiveRoot z d) :
      eval z (cyclotomic (d*p^j) ℂ) = (p:ℂ) * aeval z U := by
    have e := congrArg (aeval z)
      (modByMonic_add_div (cyclotomic (d*p^j) ℤ) (cyclotomic.monic d ℤ))
    rw [hU,_root_.map_add,_root_.map_mul,_root_.map_mul,aeval_C,
      (cyclo_dvd_iff hd hz _).mp (dvd_refl _),zero_mul,add_zero,cyclo_eval] at e
    simpa using e.symm
  have heq : crossNorm d (d*p^j) =
      (p:ℝ)^d.totient * ∏ z ∈ primitiveRoots d ℂ, ‖aeval z U‖ := by
    rw [crossNorm,← Complex.card_primitiveRoots,← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro z hz
    rw [hev _ ((mem_primitiveRoots hd).mp hz),norm_mul,Complex.norm_natCast]
  have hn : ¬cyclotomic d ℤ ∣ U := by
    intro h
    have hn' := cross_pos hd (Nat.mul_pos hd (pow_pos hp.pos _)) hne
    have h0 := Complex.isPrimitiveRoot_exp d hd.ne'
    rw [heq,prod_eq_zero ((mem_primitiveRoots hd).mpr h0),mul_zero] at hn'
    · exact lt_irrefl _ hn'
    · rw [(cyclo_dvd_iff hd h0 U).mp h,norm_zero]
  rw [heq]
  exact le_mul_of_one_le_right (by positivity) (product_one_le hd hn)

theorem cross_ratio_exact (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) (h : d ∣ e) :
    crossNorm d e = if IsPrimePow (e/d) then ((e/d).minFac:ℝ)^d.totient else 1 := by
  have hh := scalar_ratio he h hne
  split_ifs at hh ⊢ with hp
  · have hl := hh.norm_upper hd (Nat.minFac_pos _)
    refine hl.antisymm ?_
    obtain ⟨p,j,hp',heq⟩ := power_cases hp
    have hu : d * p^(j+1) = e := by rw [← heq,Nat.mul_div_cancel' h]
    rw [heq,minFac_pow_succ hp']
    simpa only [hu] using cross_lower hp' hd (j+1) (by rwa [hu])
  · have hu := hh.norm_upper hd (by decide)
    rw [Nat.cast_one,one_pow] at hu
    exact hu.antisymm (cross_ge_one hd he hne)

theorem cross_exact (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) :
    crossNorm d e =
      if d ∣ e ∧ IsPrimePow (e/d) then ((e/d).minFac:ℝ)^d.totient
      else if e ∣ d ∧ IsPrimePow (d/e) then ((d/e).minFac:ℝ)^e.totient
      else 1 := by
  by_cases h : d ∣ e
  · have h' : ¬e ∣ d := fun h' => hne (Nat.dvd_antisymm h h')
    simp only [cross_ratio_exact hd he hne h,h,h',true_and,false_and,if_false]
  · simp only [h,false_and,if_false]
    by_cases h' : e ∣ d
    · simp only [h',true_and,cross_swap hd he,cross_ratio_exact he hd hne.symm h']
    · rw [if_neg (fun h => h' h.1)]
      have hu := (scalar_one_iff.mpr (coprime_incomparable hd he h h')).norm_upper hd (by decide)
      rw [Nat.cast_one,one_pow] at hu
      exact hu.antisymm (cross_ge_one hd he hne)

end
end Arithmetic
