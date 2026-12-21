import Arithmetic.RowMeans

/-! Time and residue coordinates are averaged independently.
The resulting moment error is uniform over all phases fixed by J. -/
namespace Arithmetic.ContinuousTime
open MeasureTheory Finset Legendre
noncomputable section

def spectrum (J : ℕ) (F : Profile) (z : ℂ) (i : ℕ) :=
  (∑ r ∈ range J, (coefficient (F r) i:ℂ) * z^r) / J

def slack (J : ℕ) (F : Profile) := (∑ r ∈ range J, deficit (F r))/J

def quadCost (D : ℕ) := 4 * slopeBound D + bound D

variable {F : Profile} {z : ℂ} {n i J r D : ℕ}

theorem power_site (hz : z^J = 1) (r i : ℕ) : z^(site J r i) = z^r := by
  rw [site,pow_add,pow_mul,hz,one_pow,one_mul]

theorem residue_expansion (hJ : 0 < J) (hz : z^J = 1) (n i : ℕ) (F : Profile) :
    observed n (read n J F) z i =
      (∑ r ∈ range J, ((∑ t ∈ range (count n J r),
        avg (count n J r) t (F r) * weight i (point n (site J r t+1)) : ℝ):ℂ) * z^r) / n := by
  rw [observed,normalized,by_residue hJ]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [read_site _ (mem_range.mp hr),Legendre.column,power_site hz,Complex.ofReal_mul,weight]
  ring

theorem read_cost (hJ : 0 < J) (hn : J ≤ n) (hf : Bounded J F 1)
    (hi : i ≤ D) (hz : z^J = 1) (hu : ‖z‖ = 1) :
    ‖observed n (read n J F) z i - spectrum J F z i‖ ≤ J * quadCost D / n := by
  let g (r : ℕ) := ∑ t ∈ range (count n J r),
    avg (count n J r) t (F r) * weight i (point n (site J r t+1))
  have hn0 := hJ.trans_le hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have he : spectrum J F z i =
      (∑ r ∈ range J, ((n:ℂ)/J * coefficient (F r) i)*z^r) / n := by
    simp only [spectrum,mul_assoc,← mul_sum]
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hn']
  rw [he,residue_expansion hJ hz,← sub_div,norm_div,Complex.norm_natCast,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (quadCost D) ?_).trans_eq ?_)
  · intro r hr
    rw [← sub_mul,norm_mul,norm_pow,hu,one_pow,mul_one,
      ← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
      ← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact row_cost hJ hn (mem_range.mp hr) (hf _ (mem_range.mp hr)) (weight_cont _)
      (fun _ hx => column_sup hi hx) (column_lip hi) (by unfold slopeBound; positivity)
  · rw [card_range,nsmul_eq_mul]

theorem mass_cost (hJ : 0 < J) (hn : J ≤ n) (hf : Bounded J F 1) :
    |(∑ j ∈ range n, read n J F j)/n - (∑ r ∈ range J, timeMean (F r))/J| ≤ J/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hJ.trans_le hn
  have he : (∑ r ∈ range J, timeMean (F r))/J =
      (∑ r ∈ range J, ((n:ℝ)/J) * timeMean (F r))/n := by
    rw [← mul_sum,div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hn'.ne']
  rw [by_residue hJ,he,← sub_div,abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn',← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_)
  · intro r hr
    have hr' := mem_range.mp hr
    simp only [read_site _ hr',sum_avg (count_pos hJ hn r) (hf _ hr').integrable]
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (count_ratio hJ n r)).trans (hf _ hr').mean_le
  · rw [card_range,nsmul_eq_mul,mul_one]

theorem spare_cost (hJ : 0 < J) (hn : J ≤ n) (hf : Bounded J F 1) :
    |(∑ j ∈ range n, read n J (spare F) j)/n - slack J F| ≤ J/(n:ℝ) :=
  mass_cost hJ hn hf.spare_bound

theorem toProduct_cost (hJ : 0 < J) (hn : J ≤ n) {u : ℕ → ℝ} (hu : ∀ j < n, |u j| ≤ 1)
    (hi : i ≤ D) (hz : z^J = 1) (hw : ‖z‖ = 1) :
    ‖observed n u z i - spectrum J (toProduct n J u) z i‖ ≤ J * quadCost D / n := by
  have he : observed n u z i = observed n (read n J (toProduct n J u)) z i := by
    rw [observed,observed,normalized,normalized]
    congr 1
    exact sum_congr rfl fun j hj => by rw [read_toProduct hJ (mem_range.mp hj)]
  rw [he]
  exact read_cost hJ hn (toProduct_bounded hJ hn hu) hi hz hw

theorem slack_lower {ρ : ℝ} (hJ : 0 < J) (hf : Bounded J F (1-ρ)) :
    ρ ≤ slack J F := by
  have hp : (0:ℝ) < J := by exact_mod_cast hJ
  rw [slack,le_div_iff₀ hp,mul_comm,← nsmul_eq_mul,← card_range J,← sum_const,card_range]
  apply sum_le_sum
  intro r hr
  have hb := hf _ (mem_range.mp hr)
  have he : OnUnit (fun t => |F r t|) (1-ρ) :=
    ⟨continuous_abs.measurable.comp hb.meas, fun t ht => by rw [abs_abs]; exact hb.bound _ ht⟩
  rw [hb.deficit_eq]
  exact le_sub_comm.mpr ((le_abs_self _).trans he.mean_le)

end
end Arithmetic.ContinuousTime
