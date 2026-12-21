import Arithmetic.UniformPeriods

/-! A direct uniform form of the first estimate, retaining its
dependence on the intensity and the analysis threshold. -/
namespace Arithmetic
open Filter Finset
noncomputable section

variable {m : ℕ} {u t c δ x a : ℝ}

theorem sizeAt_log_bounds (hm : 0 < m) (hu : 0 < u)
    (h : |Real.log u / scale m - x| < δ) :
    sizeAt m (x-δ) ≤ u ∧ u ≤ sizeAt m (x+δ) := by
  obtain ⟨hl,hh⟩ := abs_lt.mp h
  rw [← Real.log_le_log_iff (sizeAt_pos _ _) hu,← Real.log_le_log_iff hu (sizeAt_pos _ _),
    sizeAt,sizeAt,Real.log_exp,Real.log_exp]
  exact ⟨(le_div_iff₀ (scale_pos hm)).mp (by linarith),(div_le_iff₀ (scale_pos hm)).mp
    (by linarith)⟩

theorem pointwise_div (hc : 0 ≤ c) (hl : sizeAt m (x-δ) ≤ u) (hd : 4 ≤ sizeAt m δ)
    (h : u*c ≤ 4*sizeAt m (t+δ)) : c ≤ sizeAt m (t-x+3*δ) := by
  apply le_of_mul_le_mul_left _ (sizeAt_pos m (x-δ))
  rw [← sizeAt_add,show x - δ + (t - x + 3*δ) = δ + (t+δ) by ring,sizeAt_add]
  exact ((mul_le_mul_of_nonneg_right hl hc).trans h).trans
    (mul_le_mul_of_nonneg_right hd (sizeAt_pos _ _).le)

theorem pointwise_ordinary (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ cap m → ∀ r : Bool, ∀ a : ℝ,
      1/8 ≤ a → a ≤ 7/8 →
      let x := intensity m k
      ((gaps m k r).card:ℝ) ≤ sizeAt m (min 1 (max (x/a) a) - x + η) := by
  have hd : 0 < η/3 := by linarith
  filter_upwards [eventually_ge_atTop 2, forty_one _ hd,ordinary_count, sizeAt_const 4 hd,
    eps_zero.eventually_lt_const (show 0 < η/6 by linarith)] with m hm he hc h4 heps
  intro k hk0 hk r a ha ha'
  obtain ⟨hl,hw⟩ := he k hk0 hk a ha ha'
  have hm0 : 0 < m := by omega
  have hL := (sizeAt_log_bounds hm0 (by exact_mod_cast mandatory_pos hm k) hl).1
  have hW := (sizeAt_log_bounds hm0 (by exact_mod_cast ordinary_pos m k a) hw).2
  let x := intensity m k
  let b := max (x/a) a
  change ((gaps m k r).card:ℝ) ≤ sizeAt m (min 1 b - x + η)
  rw [show min 1 b - x + η = min 1 b - x + 3*(η/3) by ring]
  apply pointwise_div (by positivity) hL h4
  rcases le_total 1 b with h|h
  · rw [min_eq_left h]
    have h' : (mandatory m k:ℝ)*(gaps m k r).card ≤ 2*(block m:ℝ) := by
      exact_mod_cast mandatory_count hm k r
    have hh := sizeAt_mono m (show 1 ≤ 1 + η/3 by linarith)
    rw [sizeAt_one] at hh
    linarith [sizeAt_pos m (1+η/3)]
  rw [min_eq_right h]
  have hw' := hW.trans (sizeAt_mono m (show x/a + η/3 ≤ b+η/3 by
    linarith [show x/a ≤ b from le_max_left _ _]))
  have he' := sizeAt_mono m (show a + 2*eps m ≤ b+η/3 by
    linarith [show a ≤ b from le_max_right _ _])
  linarith only [hc k r a ha ha',hw',he']

theorem root_quarter : PerRequest (1/4) := by
  intro η hη
  filter_upwards [pointwise_ordinary η hη,eventually_ge_atTop 4] with m he hm
  intro k hk0 hk r
  let x := intensity m k
  have hx : 0 ≤ x := (intensity_range hm hk).1
  rw [← sizeAt_eq]
  by_cases hu : x ≤ 49/64
  · obtain ⟨hl,hh,hq⟩ := quarter_choice hx hu
    refine (he k hk0 hk r _ hl hh).trans (sizeAt_mono m ?_)
    change min 1 _ - x + η ≤ _
    exact add_le_add_right ((sub_le_sub_right (min_le_right _ _) x).trans hq) _
  refine (he k hk0 hk r (1/8) le_rfl (by norm_num)).trans (sizeAt_mono m ?_)
  change min 1 (max (x / (1/8)) (1/8)) - x + η ≤ _
  linarith [min_le_left (1:ℝ) (max (x / (1/8)) (1/8))]

theorem manuscript_quarter : ByBlock exceptions (1/4) ∧ UpTo through (1/4) :=
  ⟨root_quarter.simultaneous,through_le root_quarter.simultaneous (by norm_num)⟩

end
end Arithmetic
