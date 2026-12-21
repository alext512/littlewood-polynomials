import Arithmetic.BlurBudget

/-! Strict exponent margins pay the complete list of numerical costs.
The auxiliary threshold u plays the role of b − τ in (57). -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

variable {a b u v w θ x : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem core_threshold (ha : 0 < a) (hab : a < b) (hx : x < v)
    (hv : 0 < v) (hv' : v < 1) :
    ∃ u : ℝ, a < u ∧ u < b ∧ x/u - (x + (x/b - x/v)) < 1-v := by
  have hb := ha.trans hab
  have h : x/b - (x + (x/b - x/v)) < 1-v := by
    have hh := mul_lt_mul_of_pos_right hx (sub_pos.mpr hv')
    have he : x/v < 1-v+x := (div_lt_iff₀ hv).mpr (by linarith)
    linarith
  have ht : Tendsto (fun u : ℝ => u) (𝓝[<] b) (𝓝 b) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := ((tendsto_const_nhds.div ht hb.ne').sub_const (x + (x/b - x/v))).eventually_lt_const h
  have hl : ∀ᶠ u in 𝓝[<] b, u < b := self_mem_nhdsWithin
  exact ((ht.eventually_const_lt hab).and (hl.and hu)).exists

theorem Regime.blur_budget (h : Regime M K x) (hb : Tendsto A atTop (𝓝 b))
    (ha : 0 < a) (ha' : a < 1) (hx : x/a < θ) (ht : θ < 1)
    (htw : θ < w) (hs : 2*w-1 < θ) (hw : w < b)
    (hu : 0 < u) (hub : u < b) (hv : 0 < v) (hv' : v ≤ 1) (hbv : ∀ᶠ i in atTop, A i ≤ v)
    (hl : x/u - (x + (x/b - x/v)) < 1-v) (haw : 1-v+a ≤ w) :
    ∀ᶠ i in atTop, BlurBudget (M i) (stride (M i) (K i) a) (corePeriod (M i) (K i) u (A i) v)
      a u w θ (sizeAt (M i) (A i)) := by
  have hb' : b ≤ v := le_of_tendsto hb hbv
  have hm := h.blocks
  have hj := h.stride_growth ha ha'
  have hc := growth_log hm
    (Eventually.of_forall fun _ => by exact_mod_cast corePeriod_pos _ _ _ _ _)
    (h.core_limit hb hu hub hv hv' hbv)
  have he := (growth_size M a).reserve hm
  have hU := (growth_size M u).reserve hm
  have hV := (growth_vary M hb).reserve hm
  have hD := growth_size M w
  have h₁ := (hj.const_mul hm (by norm_num : (0:ℝ) ≤ 8)).bound _ (hx.trans htw)
  have h₂ := (hD.const_mul hm (by norm_num : (0:ℝ) ≤ 4)).le (above_block M)
    ((hw.trans_le hb').trans_le hv')
  have h₃ := (((growth_size M (2*w-1)).polynomial hm 280).const_mul hm
    (by norm_num : (0:ℝ) ≤ 160)).bound _ hs
  have h₄ := ((hD.const_mul hm (by norm_num : (0:ℝ) ≤ 3)).add_max
    (hU.const_mul hm (by norm_num : (0:ℝ) ≤ 12)) hm).le (above_vary M hb) (max_lt hw hub)
  have h₅ := ((hc.const_mul hm (by norm_num : (0:ℝ) ≤ 16)).mul hV).le (above_block M)
    (by linarith only [hl,hb'])
  have h₆ := ((hc.const_mul hm (by norm_num : (0:ℝ) ≤ 128)).mul he).bound w
    (by linarith only [hl,haw])
  filter_upwards [h.base_budget ha ha' hx ht,h₁,h₂,h₃,h₄,h₅,h₆]
    with i hi h1 h2 h3 h4 h5 h6
  rw [← mul_assoc] at h3
  exact ⟨hi,h1,h2,h3,h4,h5,h6⟩

end
end Arithmetic
