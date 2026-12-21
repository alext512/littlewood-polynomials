import Arithmetic.ContinuousRates
import Arithmetic.Numeric

/-! The two auxiliary constants can be fixed independently of the block.
The tail cutoff moves with the first missing prime. -/
namespace Arithmetic.ContinuousTime
open Filter
open scoped Topology
noncomputable section

def exponent (x b η τ : ℝ) := x/(b-τ) - (x + (x/b - x/(1-η)))

structure Threshold (x a b η τ γ : ℝ) : Prop where
  tau : 0 < τ
  gamma : 0 < γ
  kept : a < b - τ
  range : 4*γ < τ
  small : γ < η/4
  saving : exponent x b η τ < η - 4*γ

variable {x a b η τ γ : ℝ} {M K : ℕ → ℕ} {A : ℕ → ℝ}

theorem threshold (ha : 0 < a) (hab : a < b) (hx : x < 1-η) (hv : 0 < 1-η) (hη : 0 < η) :
    ∃ τ γ, Threshold x a b η τ γ := by
  obtain ⟨u,hu,hu',h⟩ := core_threshold ha hab hx hv (by linarith)
  let t := b-u
  have ht : 0 < t := sub_pos.mpr hu'
  have he : b-t = u := by unfold t; ring
  have hh : exponent x b η t < η := by unfold exponent; rw [he]; linarith
  obtain ⟨g,hg,hg'⟩ := exists_between (by
    exact lt_min (lt_min ht hη) (sub_pos.mpr hh) : 0 < min (min t η) (η-exponent x b η t))
  rw [lt_min_iff,lt_min_iff] at hg'
  exact ⟨t,g/4,ht,by positivity,by rw [he]; exact hu,by linarith,by linarith,by linarith⟩

theorem fifty_seven (h : Threshold x a b η τ γ) (hv : 0 < 1-η) :
    x*η/(1-η) + x/(b-τ) - x/b < η - 4*γ := by
  have he : x*η/(1-η) = x/(1-η)-x := by
    field_simp
    ring
  rw [he]
  have hs := h.saving
  unfold exponent at hs
  linarith

theorem moving_core (hr : Regime M K x) (hb : Tendsto A atTop (𝓝 b))
    (ha : 0 < a) (hη : 0 < η) (hv : 0 < 1-η) (hbv : ∀ᶠ i in atTop, A i ≤ 1-η)
    (h : Threshold x a b η τ γ) :
    Tendsto (fun i => Real.log (corePeriod (M i) (K i) (A i - τ) (A i) (1-η))/scale (M i))
      atTop (𝓝 (exponent x b η τ)) := by
  apply hr.lcm_limit (Eventually.of_forall fun _ => core_sub _ _ _ _ _)
  have hc := hr.common_limit hb (by linarith [h.tau,h.kept]) hv (by linarith) hbv
  apply ((hr.over_limit (hb.sub_const τ) (ha.trans h.kept)).sub hc).congr'
  filter_upwards [hbv,hr.blocks.eventually_gt_atTop 0] with i hi hm
  rw [core_mass hm _ (sub_le_self _ h.tau.le) hi (by linarith),sub_div]

theorem sixty (hr : Regime M K x) (hb : Tendsto A atTop (𝓝 b))
    (ha : 0 < a) (hη : 0 < η) (hv : 0 < 1-η) (hbv : ∀ᶠ i in atTop, A i ≤ 1-η)
    (h : Threshold x a b η τ γ) :
    ∀ᶠ i in atTop, (corePeriod (M i) (K i) (A i - τ) (A i) (1-η):ℝ) ≤
      sizeAt (M i) (η-3*γ) :=
  (growth_log hr.blocks (Eventually.of_forall fun _ => by exact_mod_cast corePeriod_pos _ _ _ _ _)
    (moving_core hr hb ha hη hv hbv h)).bound _ (by linarith [h.saving,h.gamma])

end
end Arithmetic.ContinuousTime
