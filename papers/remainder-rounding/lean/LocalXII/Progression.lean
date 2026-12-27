import LocalXII.FixedScale
import LocalXII.SmallCost
import LocalXII.Advice

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Spec
open Filter

variable {a b k n p d j : ℕ} {ε : ℝ}

def endpoint (a b j : ℕ) :=
  along a b j / rho a b - 9432 / rho a b * Real.log (along a b j)

theorem progression (ha : 0 < a) (hb : 0 < b) (even : 2 ∣ b) (pe : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 0 < k → (k:ℝ) ≤ endpoint a b j →
      k < T (a*b^j) ∧ logB (a*b^j) k = k*rho a b ∧
      (2*k:ℝ)^4716 * B (a*b^j) k ≤ (a*b^j:ℕ) ∧
      vanCost k ≤ ε * along a b j ∧ Real.exp (1600*vanCost k) ≤ (a*b^j:ℕ) ∧
      ∀ mode, RightSign mode k → ∃ f, Result (a*b^j) k mode f := by
  have two := Nat.le_of_dvd hb even
  have up := along_top ha (by omega : 1 < b)
  have hr := (rho_bounds a hb).1
  filter_upwards [scale_on_progressions ha hb even,
    up.eventually (linear_small hr (show 0 < min ε (1/1600) by positivity)),
    up.eventually (eventually_ge_atTop (1:ℝ)),up.eventually (eventually_ge_atTop (2/rho a b))]
    with j eq sm above big k hk margin
  have le : (k:ℝ) ≤ along a b j / rho a b :=
    margin.trans (sub_le_self _ (mul_nonneg (by positivity) (Real.log_nonneg above)))
  obtain ⟨pick,he⟩ := eq k hk le
  have long := fixed_margin hr (by positivity : 0 < a*b^j) hk big he margin above
  have l := sm k hk le
  have pay : Real.exp (1600*vanCost k) ≤ (a*b^j:ℕ) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    have bill := l.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (zero_le_one.trans above))
    change _ ≤ along a b j
    linarith only [bill]
  refine ⟨pick,he,long,l.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (zero_le_one.trans above)),pay,?_⟩
  exact fun _ sg => without_advice hk pick sg long pay

theorem sublinear (seq : ℕ → ℕ) (large : ∀ᶠ n in atTop, 0 < seq n)
    (slow : Asymptotics.IsLittleO atTop (fun n => (seq n : ℝ))
      (fun n => (Real.log n / Real.log (Real.log n))^2)) :
    Asymptotics.IsLittleO atTop (fun n => vanCost (seq n)) (fun n => Real.log n) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε pe
  obtain ⟨c,pc,bound⟩ := threshold_cost pe
  have hi := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large,slow.bound pc,hi.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp hi).eventually (eventually_ge_atTop (1:ℝ))]
    with n hk h hl ll
  simp only [Function.comp_apply] at hl ll
  have v : 0 ≤ vanCost (seq n) := mul_nonneg (Real.sqrt_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*seq n by omega)))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg
    (by positivity)] at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg v,abs_of_nonneg (Real.log_natCast_nonneg n)]
  exact bound _ hl ll _ hk h

end Spec

end
end LocalXII
