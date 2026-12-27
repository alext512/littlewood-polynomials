import XII.Depths

/-! Mixed rows lie below L. Higher listed powers have relative charge tending uniformly to zero. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d L r : ℕ} {a A ε : ℝ}

theorem horizon_wins (a : ℝ) :
    ∀ᶠ r : ℕ in atTop, a * r * Real.log (r:ℝ) < horizon r := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (log_power_small (16 * a^2) 2),
    eventually_ge_atTop 2] with r hr hs
  have ht := hs.trans (horizon_ge r)
  have he : (horizon r:ℝ)+1 ≤ 2*horizon r := by
    have hu : (2:ℝ) ≤ horizon r := by exact_mod_cast ht
    linarith
  have hv : (r:ℝ)^3 < ((horizon r:ℝ)+1)^2 := by exact_mod_cast (horizon_spec r).2
  have hw := hv.trans_le (pow_le_pow_left₀ (by positivity) he 2)
  by_contra! hge
  have hge' := pow_le_pow_left₀ (by positivity) hge 2
  have hu := mul_le_mul_of_nonneg_right hr (sq_nonneg (r:ℝ))
  have hz : (0:ℝ) < horizon r := by exact_mod_cast (by omega : 0 < horizon r)
  linarith only [hu,hw,hge',sq_pos_of_pos hz]

theorem Family.mixed_scale (h : Family P Q) (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop,
      16*ratioK (sites P Q r) (demand Q r)*level (demand Q r) < a*horizon r := by
  filter_upwards [horizon_wins (192*(Q.totient:ℝ)/a),eventually_ge_atTop (3*Q.totient)]
    with r hh hr
  have hp := h.phi_two
  have hr' : 0 < r := by omega
  have hk := (pow_pos hr' 3).trans_le (h.k_lower r)
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (h.ratio_upper hr')
    (by norm_num : (0:ℝ) ≤ 16)) (h.level_le hr) (level_pos hk).le (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ ha] at hh
  linarith only [hh,he]

theorem Range.mixed_bound (h : Range n k) (hm : Mixed n k d) :
    (d:ℝ) ≤ 16*ratioK n k*level k := by
  obtain ⟨P,Q,hp,rfl,hu⟩ := hm
  rw [ratioK,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ h.log_pos,Nat.cast_mul]
  exact h.mix_size hp hu

theorem pure_pass (hd : IsPrimePow d) (hc : 0 < copies n k d) :
    level k ≤ score k d := by
  rw [copies_pp hd,pureCount] at hc
  by_contra he
  rw [if_neg he] at hc
  exact lt_irrefl _ hc

theorem Range.pure_depth (h : Range n k) (hd : IsPrimePow d) (hu : 0 < copies n k d) :
    depth n k d * d ≤ 2*ratioK n k*level k := by
  have he : (d:ℝ) ≤ 2 * d.totient := by exact_mod_cast twice_totient hd
  have ht : Real.log d.minFac ≤ level k := Real.log_le_log (by exact_mod_cast Nat.minFac_pos _)
    (by exact_mod_cast cutoff_base h.pos hd (pure_pass hd hu))
  calc _
      ≤ depth n k d * (2 * d.totient) :=
        mul_le_mul_of_nonneg_left he (h.depth_pos hd).le
    _ = 2 * (depth n k d * d.totient) := by ring
    _ ≤ _ := by
      rw [depth_phi _ _ hd,← mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by have := h.ratio_pos; positivity)

theorem Family.high_small (h : Family P Q) (ha : 0 < a) :
    ∀ᶠ r : ℕ in atTop, ∀ d : ℕ, IsPrimePow d → horizon r < d →
      0 < copies (sites P Q r) (demand Q r) d →
        depth (sites P Q r) (demand Q r) d < a := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,h.mixed_scale ha] with r hm hh
  intro d hd hu hc
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α:=ℝ) d)
  have he := hm.1.pure_depth hd hc
  linarith only [he,hh,mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℝ) |>.mpr hu) ha,
    mul_nonneg hm.1.ratio_pos.le (level_pos hm.1.pos).le]

structure Thin (n k L : ℕ) : Prop where
  mixed : ∀ d : ℕ, Mixed n k d → d < L
  high : ∀ d : ℕ, L < d → 0 < copies n k d →
    IsPrimePow d ∧ b n k d = 0 ∧ copies n k d = 1

theorem Family.thin (h : Family P Q) :
    ∀ᶠ r : ℕ in atTop, Thin (sites P Q r) (demand Q r) (horizon r) := by
  obtain ⟨A,hA⟩ := cheb_exists
  filter_upwards [h.mild hA,h.mixed_scale zero_lt_one,h.high_small zero_lt_one,
    eventually_gt_atTop 0] with r hm he hh hr
  rw [one_mul] at he
  have ht (d : ℕ) (hd : Mixed (sites P Q r) (demand Q r) d) : d < horizon r := by
    exact_mod_cast (hm.1.mixed_bound hd).trans_lt he
  refine ⟨ht,?_⟩
  intro d hu hc
  have hv := hr.trans_le (horizon_ge r)
  have hp : IsPrimePow d := by
    by_contra hd
    rw [copies,if_neg (by omega : d ≠ 1),if_neg hd,if_neg (fun ht' =>
      (not_lt_of_ge hu.le) (ht d ht'))] at hc
    exact lt_irrefl _ hc
  have hb : b (sites P Q r) (demand Q r) d = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hy
    have hl := (b_pos hm.1.pos hm.1.order.le).mp hy
    have hx := hh d hp hu hc
    rw [depth,div_lt_iff₀ hm.1.log_pos,one_mul] at hx
    exact (not_lt_of_ge hx.le) hl
  refine ⟨hp,hb,?_⟩
  rw [copies_pp hp,pureCount,if_pos (pure_pass hp hc),if_pos hb]

end
end XII
