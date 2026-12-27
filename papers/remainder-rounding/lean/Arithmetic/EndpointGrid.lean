import Arithmetic.LegendreNorm

/-! Quadrature with either endpoint, with the full first-order
error for a Lipschitz function. -/
namespace Arithmetic.Legendre
open Polynomial Finset
noncomputable section

def point (b j : ℕ) : ℝ := (j:ℝ) / b

variable {b j o : ℕ} {S : ℝ} {f : ℝ → ℝ}

theorem point_step (b j : ℕ) : point b (j+1) - point b j = 1/(b:ℝ) := by
  rw [point,point,Nat.cast_succ,← sub_div,add_sub_cancel_left]

theorem point_zero (b : ℕ) : point b 0 = 0 := by simp [point]

theorem point_one (hb : 0 < b) : point b b = 1 := div_self (by positivity : (b:ℝ) ≠ 0)

theorem point_mono (b : ℕ) : Monotone (point b) := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem point_mem (hb : 0 < b) (hj : j ≤ b) : point b j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(point_zero b).symm.le.trans (point_mono b (Nat.zero_le j)),
    (point_mono b hj).trans (point_one hb).le⟩

def Lip (f : ℝ → ℝ) (S : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x-f y| ≤ S * |x-y|

theorem cell_error (hf : Continuous f) (hl : Lip f S) (hS : 0 ≤ S)
    (hj : j < b) (ho : o ≤ 1) :
    |f (point b (j+o)) / b - ∫ x in point b j..point b (j+1), f x| ≤
      S * (1/b) * (1/b) := by
  have hb : 0 < b := by omega
  have hm := point_mono b (show j ≤ j+1 by omega)
  have he : f (point b (j+o)) / b =
      ∫ _ in point b j..point b (j+1), f (point b (j+o)) := by
    rw [intervalIntegral.integral_const,point_step,smul_eq_mul]
    ring
  rw [he,← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _),← Real.norm_eq_abs]
  conv_rhs => rhs; rw [← point_step b j,← abs_of_nonneg (sub_nonneg.mpr hm)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hm] at hx
  have h1 := point_mem hb (show j+1 ≤ b by omega)
  have h0 := point_mem hb (show j ≤ b by omega)
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨h0.1.trans hx.1.le,hx.2.trans h1.2⟩
  rw [Real.norm_eq_abs]
  refine (hl _ (point_mem hb (by omega)) x hx').trans (mul_le_mul_of_nonneg_left ?_ hS)
  rw [← point_step b j]
  have h2 := point_mono b (show j ≤ j+o by omega)
  have h3 := point_mono b (show j+o ≤ j+1 by omega)
  exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem riemann (hf : Continuous f) (hl : Lip f S) (hS : 0 ≤ S)
    (hb : 0 < b) (ho : o ≤ 1) :
    |(∑ j ∈ range b, f (point b (j+o))) / b - ∫ x in (0:ℝ)..1, f x| ≤ S / b := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (μ := MeasureTheory.volume) (a := point b) (n := b) (fun _ _ => hf.intervalIntegrable _ _)
  rw [point_zero,point_one hb] at he
  rw [← he,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (S * (1/b) * (1/b)) fun j hj =>
    cell_error hf hl hS (mem_range.mp hj) ho).trans_eq ?_
  rw [card_range,nsmul_eq_mul]
  field_simp
  ring

theorem node_change (hl : Lip f S) (hj : j < b) :
    |f (point b (j+1)) - f (point b j)| ≤ S / b := by
  have hb : 0 < b := by omega
  have he := hl _ (point_mem hb hj) _ (point_mem hb hj.le)
  rwa [point_step,abs_of_pos (by positivity : 0 < 1/(b:ℝ)),mul_one_div] at he

end
end Arithmetic.Legendre
