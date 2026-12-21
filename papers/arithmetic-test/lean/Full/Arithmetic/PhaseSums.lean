import Arithmetic.ColumnProducts
import Arithmetic.Arc

/-! A telescoping bound for unequal discrete phases. The power
separation estimate uses a complete period of the ratio. -/
namespace Arithmetic.Legendre
open Polynomial Finset
noncomputable section

variable {b o T D i j : ℕ} {q : ℂ} {f : ℝ → ℝ} {S : ℝ}

def phaseSum (b o : ℕ) (q : ℂ) (f : ℝ → ℝ) :=
  ∑ j ∈ range b, q^j * (f (point b (j+o)):ℂ)

theorem separation (ht : 0 < T) (hq : q^T = 1) (hu : ‖q‖ = 1) (hn : q ≠ 1) :
    1 ≤ (T:ℝ) * ‖1-q‖ := by
  have he : ∑ j ∈ range T, ((1:ℂ)-q^j) = T := by
    rw [sum_sub_distrib,geom_sum_eq hn,hq,sub_self,zero_div,sub_zero]
    simp
  have h := norm_sum_le (range T) (fun j => (1:ℂ)-q^j)
  rw [he,Complex.norm_natCast] at h
  have hh : (T:ℝ) ≤ T * ((T:ℝ) * ‖1-q‖) := by
    refine h.trans ((sum_le_card_nsmul _ _ ((T:ℝ) * ‖1-q‖) ?_).trans_eq ?_)
    · intro j hj
      have ha := unit_pow_sub (z := 1) norm_one hu j
      rw [one_pow] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (mem_range.mp hj).le) (norm_nonneg _))
    · rw [card_range,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ))
  rwa [mul_one]

theorem phase_change (hb : 0 < b) (hu : ‖q‖ = 1) (hl : Lip f S) :
    ‖phaseSum b 1 q f - phaseSum b 0 q f‖ ≤ S := by
  rw [phaseSum,phaseSum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (S/b) ?_).trans_eq ?_)
  · intro j hj
    rw [add_zero,← mul_sub,norm_mul,norm_pow,hu,one_pow,one_mul,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact node_change hl (mem_range.mp hj)
  · rw [card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

theorem phase_ends (hb : 0 < b) (q : ℂ) (f : ℝ → ℝ) :
    phaseSum b 0 q f - q * phaseSum b 1 q f = (f 0:ℂ) - q^b * (f 1:ℂ) := by
  have he := sum_range_sub' (fun j => q^j * (f (point b j):ℂ)) b
  simp only [point_zero,pow_zero,one_mul,point_one hb,pow_succ',mul_assoc] at he
  simpa only [phaseSum,add_zero,mul_sum,← sum_sub_distrib,mul_assoc] using he

theorem phase_le (hb : 0 < b) (ho : o ≤ 1) (hu : ‖q‖ = 1) (hl : Lip f S)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| ≤ S) :
    ‖1-q‖ * ‖phaseSum b o q f‖ ≤ 3*S := by
  have he' : ‖phaseSum b 0 q f - q*phaseSum b 1 q f‖ ≤ S+S := by
    rw [phase_ends hb]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_pow,hu,one_pow,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (hf _ ⟨le_rfl,zero_le_one⟩) (hf _ ⟨zero_le_one,le_rfl⟩)
  have hc := phase_change hb hu hl
  rw [← norm_mul]
  interval_cases o
  · rw [show (1-q)*phaseSum b 0 q f =
        (phaseSum b 0 q f - q*phaseSum b 1 q f) +
          q*(phaseSum b 1 q f - phaseSum b 0 q f) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hu,one_mul]
    linarith
  · rw [show (1-q)*phaseSum b 1 q f =
        (phaseSum b 0 q f - q*phaseSum b 1 q f) +
          (phaseSum b 1 q f - phaseSum b 0 q f) by ring]
    exact (norm_add_le _ _).trans (by linarith)

theorem off_diagonal_grid (hi : i ≤ D) (hj : j ≤ D) (hb : 0 < b) (ho : o ≤ 1)
    (ht : 0 < T) (hq : q^T = 1) (hu : ‖q‖ = 1) (hn : q ≠ 1) :
    ‖phaseSum b o q (factor i j) / (b:ℂ)‖ ≤ 3 * T * quadBound D / b := by
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc := phase_le hb ho hu (factor_lip hi hj) (fun _ hx => factor_sup hi hj hx)
  have h := le_mul_of_one_le_left (norm_nonneg (phaseSum b o q (factor i j)))
    (separation ht hq hu hn)
  linarith only [h,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) T)]

end
end Arithmetic.Legendre
