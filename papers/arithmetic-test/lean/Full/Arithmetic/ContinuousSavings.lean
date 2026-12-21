import Arithmetic.ContinuousThreshold

/-! Strict exponent gaps in (58)–(65), with explicit uniform thresholds. -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

variable {m L p : ℕ} {a b η γ τ x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem correction_slot (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ b, 2*allowance m (sizeAt m b) ≤ sizeAt m (b-1+γ) := by
  have ht := ((growth_poly tendsto_id 21).const_mul tendsto_id (by norm_num : (0:ℝ) ≤ 2)).bound _ hg
  filter_upwards [ht] with m hm
  intro b
  rw [sizeAt_add,size_div,allowance]
  have h := mul_le_mul_of_nonneg_right hm
    (div_nonneg (sizeAt_pos m b).le (Nat.cast_nonneg (α:=ℝ) (block m)))
  exact le_trans (le_of_eq (by simp only [id_eq]; ring)) (h.trans_eq (mul_comm _ _))

theorem vanish_rate (ha : a < 0) : Tendsto (fun m => sizeAt m a) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => sizeAt m (-a)) atTop atTop := by
    exact tendsto_atTop.2 fun c => sizeAt_const c (neg_pos.mpr ha)
  have he (m : ℕ) : sizeAt m a = (sizeAt m (-a))⁻¹ := by
    rw [sizeAt,sizeAt,neg_mul,Real.exp_neg,inv_inv]
  simp_rw [he]
  exact ht.inv_tendsto_atTop

theorem tail_step (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ b τ : ℝ, 4*γ < τ →
      2 * sizeAt m (b-τ-1+γ) ≤ sizeAt m (b-1-τ+2*γ) ∧
      sizeAt m (b-1-τ+2*γ) < sizeAt m (b-1)/128 := by
  filter_upwards [sizeAt_const 2 hg,sizeAt_const 256 hg,eventually_gt_atTop 0] with m hh hu hm
  intro b τ ht
  have h : b-1-τ+2*γ = (b-τ-1+γ)+γ := by ring
  refine ⟨?_,?_⟩
  · rw [h,sizeAt_add m (b-τ-1+γ) γ,mul_comm]
    exact mul_le_mul_of_nonneg_left hh (sizeAt_pos _ _).le
  · rw [lt_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left ((by norm_num : (128:ℝ) ≤ 256).trans hu)
      (sizeAt_pos _ _).le).trans_lt ((sizeAt_add m _ _).symm.trans_lt
        (sizeAt_strict hm (by linarith)))

theorem pair_decay (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L p : ℕ) (η b : ℝ), (L:ℝ) ≤ sizeAt m (η-3*γ) →
      p ≤ m^5 → b ≤ 1-η →
      (L:ℝ)*p*(4*sizeAt m (b-1+γ)) ≤ sizeAt m (-γ) := by
  have ht := ((growth_poly tendsto_id 5).const_mul tendsto_id (by norm_num : (0:ℝ) ≤ 4)).bound _ hg
  filter_upwards [ht] with m hm
  intro L p η b hl hp hb
  have hp' : (p:ℝ) ≤ (m:ℝ)^5 := by exact_mod_cast hp
  have hu : 4*(p:ℝ) ≤ sizeAt m γ := (mul_le_mul_of_nonneg_left hp' (by norm_num)).trans hm
  rw [show (L:ℝ)*p*(4*sizeAt m (b-1+γ)) = L*(4*(p:ℝ))*sizeAt m (b-1+γ) by ring]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hl hu (by positivity) (sizeAt_pos _ _).le)
    (sizeAt_pos _ _).le).trans ?_
  rw [← sizeAt_add,← sizeAt_add]
  exact sizeAt_mono _ (by linarith)

theorem smooth_saving (hg : 0 < γ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : ℕ) (a η : ℝ), 0 < L → (L:ℝ) ≤ sizeAt m (η-3*γ) →
      sizeAt m (a+η-1) ≤ sizeAt m (a+2*η-1)/(8*(L:ℝ)) := by
  filter_upwards [sizeAt_const 8 hg] with m hm
  intro L a η hp hl
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hm hl (by positivity) (sizeAt_pos _ _).le)
    (sizeAt_pos _ _).le).trans ?_
  rw [← sizeAt_add,← sizeAt_add]
  exact sizeAt_mono _ (by linarith)

end
end Arithmetic.ContinuousTime
