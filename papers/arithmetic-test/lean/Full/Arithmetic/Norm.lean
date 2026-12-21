import Arithmetic.Lists
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The conjugate product as an integer, for every positive order. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d k : ℕ} {ζ : ℂ}

theorem integral_value {A : Type} [CommRing A] {z : A} (hz : IsIntegral ℤ z)
    (Q : ℤ[X]) : IsIntegral ℤ (aeval z Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a => rw [aeval_monomial]; exact isIntegral_algebraMap.mul (hz.pow n)

theorem integer_product_pnat (n : ℕ+) (Q : ℤ[X]) :
    ∃ b : ℤ, ∏ z ∈ primitiveRoots (n : ℕ) ℂ, aeval z Q = (b : ℂ) := by
  let L := CyclotomicField n ℚ
  let z := IsCyclotomicExtension.zeta n ℚ L
  have hz : IsPrimitiveRoot z (n : ℕ) := IsCyclotomicExtension.zeta_spec n ℚ L
  letI : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {n} ℚ L
  have hi := Algebra.isIntegral_norm ℚ (integral_value (hz.isIntegral n.pos) Q)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨b, ?_⟩
  have normid := Algebra.norm_eq_prod_embeddings ℚ ℂ (aeval z Q)
  rw [← hb] at normid
  have eq : (algebraMap ℚ ℂ) ((algebraMap ℤ ℚ) b) = (b : ℂ) := by simp
  rw [eq] at normid
  rw [normid,← prod_attach]
  let e : (L →ₐ[ℚ] ℂ) ≃ primitiveRoots (n : ℕ) ℂ :=
    hz.embeddingsEquivPrimitiveRoots ℂ (cyclotomic.irreducible_rat n.pos)
  symm
  exact Fintype.prod_equiv e (fun f => f (aeval z Q))
    (fun t => aeval t.val Q) (fun f => (aeval_algHom_apply (f.restrictScalars ℤ) z Q).symm)

theorem integer_product (hd : 0 < d) (Q : ℤ[X]) :
    ∃ b : ℤ, ∏ z ∈ primitiveRoots d ℂ, aeval z Q = (b : ℂ) :=
  integer_product_pnat ⟨d,hd⟩ Q

theorem primitive_norm (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) : ‖ζ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').mp
  rw [← norm_pow,hz.pow_eq_one,norm_one,one_pow]

theorem cyclo_dvd_iff (hd : 0 < d) (hz : IsPrimitiveRoot ζ d) (Q : ℤ[X]) :
    cyclotomic d ℤ ∣ Q ↔ aeval ζ Q = 0 := by
  rw [cyclotomic_eq_minpoly hz hd]
  refine ⟨?_,minpoly.isIntegrallyClosed_dvd (hz.isIntegral hd)⟩
  rintro ⟨U,rfl⟩
  rw [map_mul,minpoly.aeval,zero_mul]

theorem product_one_le (hd : 0 < d) {Q : ℤ[X]} (h : ¬cyclotomic d ℤ ∣ Q) :
    1 ≤ ∏ z ∈ primitiveRoots d ℂ, ‖aeval z Q‖ := by
  have nz : (∏ z ∈ primitiveRoots d ℂ, aeval z Q) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hz => mt (cyclo_dvd_iff hd ((mem_primitiveRoots hd).mp hz) Q).mpr h
  obtain ⟨b,hb⟩ := integer_product hd Q
  rw [hb] at nz
  rw [← norm_prod,hb,Complex.norm_intCast]
  have hb' : b ≠ 0 := by exact_mod_cast nz
  exact_mod_cast Int.one_le_abs hb'

theorem one_minus_product (hd : IsPrimePow d) :
    ∏ z ∈ primitiveRoots d ℂ, ‖z-1‖ = (d.minFac : ℝ) := by
  have h : eval (1:ℂ) (cyclotomic d ℂ) = d.minFac := by
    obtain ⟨p,i,hp,rfl⟩ := power_cases hd
    letI : Fact p.Prime := ⟨hp⟩
    rw [eval_one_cyclotomic_prime_pow,minFac_pow_succ hp]
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd.ne_zero),eval_prod] at h
  simp only [eval_sub,eval_X,eval_C] at h
  simp_rw [norm_sub_rev _ (1:ℂ)]
  rw [← norm_prod,h,Complex.norm_natCast]

theorem exp_score_pow (hd : IsPrimePow d) (k : ℕ) :
    Real.exp (score k d) ^ d.totient = (d.minFac : ℝ)^k := by
  have hp : (0 : ℝ) < d.minFac := by exact_mod_cast Nat.minFac_pos d
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  rw [← Real.exp_nat_mul,score,mul_div_cancel₀ _ hφ.ne',Real.exp_nat_mul,Real.exp_log hp]

/-- At least one conjugate is large. This will also apply to a missing large prime. -/
theorem large_conjugate (hd : IsPrimePow d) (k : ℕ) {Q : ℤ[X]} (hq : ¬cyclotomic d ℤ ∣ Q) :
    ∃ z : ℂ, IsPrimitiveRoot z d ∧ Real.exp (score k d) ≤ ‖(z-1)^k * aeval z Q‖ := by
  have hc : 0 < (primitiveRoots d ℂ).card := by
    rw [Complex.card_primitiveRoots]
    exact Nat.totient_pos.mpr hd.pos
  obtain ⟨z,hz,hmax⟩ := exists_max_image (primitiveRoots d ℂ)
    (fun z => ‖(z-1)^k * aeval z Q‖) (card_pos.mp hc)
  refine ⟨z,(mem_primitiveRoots hd.pos).mp hz,?_⟩
  by_contra! h
  have hu := Finset.prod_le_prod (s := primitiveRoots d ℂ)
    (f := fun z => ‖(z-1)^k * aeval z Q‖) (g := fun _ => ‖(z-1)^k * aeval z Q‖)
    (fun _ _ => norm_nonneg _) hmax
  rw [prod_const] at hu
  have ht := hu.trans_lt (pow_lt_pow_left₀ h (norm_nonneg _) hc.ne')
  simp only [norm_mul,norm_pow,prod_mul_distrib,prod_pow,one_minus_product hd,
    Complex.card_primitiveRoots, exp_score_pow hd] at ht
  exact (not_lt_of_ge (le_mul_of_one_le_right (by positivity) (product_one_le hd.pos hq))) ht

end
end Arithmetic
