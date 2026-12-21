import Arithmetic.ProgressionCells

/-! Quadrature on a single residue with no smoothness assumption
on the bounded data. Only the test function is Lipschitz. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset Legendre
noncomputable section

variable {f g : ℝ → ℝ} {a b C H : ℝ} {n i J r : ℕ}

theorem cell_cost (hJ : 0 < J) (hn : J ≤ n) (hr : r < J) (hi : i < count n J r)
    (hf : OnUnit f 1) (hg : Continuous g) (hl : Lip g H) (hH : 0 ≤ H) :
    |avg (count n J r) i f * g (point n (site J r i + 1)) -
      avg (count n J r) i (fun x => f x * g x)| ≤ H*(2*J/n) := by
  let a := point n (site J r i + 1)
  have he : a ∈ Set.Icc (0:ℝ) 1 :=
    point_mem (hJ.trans_le hn) ((site_lt hJ hr).mpr hi)
  have hi' := cell_int hf.integrable hi
  rw [avg,avg,mul_assoc,← intervalIntegral.integral_mul_const,
    ← mul_sub,← intervalIntegral.integral_sub (hi'.mul_const _) (hi'.mul_continuousOn hg.continuousOn)]
  apply avg_bound hi
  intro t ht
  have ht' := cell_mem hi ht
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound _ ht')).trans
    ((hl _ he _ ht').trans (mul_le_mul_of_nonneg_left (cell_error_site hJ hn hr hi ht) hH))

theorem count_ratio (hJ : 0 < J) (n r : ℕ) :
    |(count n J r:ℝ) - n/(J:ℝ)| ≤ 1 := by
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  rw [sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,mul_comm]
  exact count_error hJ n r

theorem row_cost (hJ : 0 < J) (hn : J ≤ n) (hr : r < J)
    (hf : OnUnit f 1) (hg : Continuous g) (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ C)
    (hl : Lip g H) (hH : 0 ≤ H) :
    |(∑ i ∈ range (count n J r), avg (count n J r) i f * g (point n (site J r i + 1))) -
      ((n:ℝ)/J) * timeMean (fun t => f t * g t)| ≤ 4*H + C := by
  let q := count n J r
  let p (x : ℝ) := f x * g x
  have hp : OnUnit p C := by
    refine ⟨hf.meas.mul hg.measurable, fun x hx => ?_⟩
    rw [show p x = f x * g x from rfl,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound _ hx)).trans (hb _ hx)
  have hq := count_pos hJ hn r
  have hn' : (0:ℝ) < n := by exact_mod_cast hJ.trans_le hn
  apply (abs_sub_le _ ((q:ℝ)*timeMean p) _).trans
  apply add_le_add
  · rw [← sum_avg hq hp.integrable,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (H*(2*J/n))
      (fun i hi => cell_cost hJ hn hr (mem_range.mp hi) hf hg hl hH)).trans ?_)
    rw [card_range,nsmul_eq_mul,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hn']
    have hh : (J:ℝ)*q ≤ 2*n := by
      have hh' : (J:ℝ) ≤ n := by exact_mod_cast hn
      linarith [(abs_le.mp (count_error hJ n r)).2]
    linarith only [mul_le_mul_of_nonneg_left hh hH]
  · change |(q:ℝ)*timeMean p - n/(J:ℝ)*timeMean p| ≤ C
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (count_ratio hJ n r)).trans hp.mean_le

end
end Arithmetic.ContinuousTime
