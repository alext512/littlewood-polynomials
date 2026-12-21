import Arithmetic.ActivePhase
import Arithmetic.ContinuousLimits

/-! The quantitative inputs for the single-prime proof, including
the strict exponent losses that are used to make the maximum vanish. -/
namespace Arithmetic.ContinuousTime
open Filter Finset
open scoped Topology
noncomputable section

structure PrimeLimits (m n k J p : ℕ) (a η τ γ : ℝ) : Prop where
  base : Limits m n k J (corePeriod m k (ratio m k p - τ) (ratio m k p) (1-η)) p
    (sizeAt m (a+2*η-1)) (sizeAt m a) (sizeAt m (ratio m k p - τ)) (Real.exp (score k p))
  slot : ∀ b, 2*allowance m (sizeAt m b) ≤ sizeAt m (b-1+γ)
  factor : 2*(m:ℝ)^5 ≤ sizeAt m γ
  tau : 0 < τ
  kept : a ≤ ratio m k p - τ
  cap : (corePeriod m k (ratio m k p - τ) (ratio m k p) (1-η):ℝ) ≤ sizeAt m (η-3*γ)
  tail : sizeAt m (ratio m k p-1-τ+2*γ) < sizeAt m (ratio m k p-1)/128
  decay : ∀ L : ℕ, (L:ℝ) ≤ sizeAt m (η-3*γ) → p ≤ m^5 → ratio m k p ≤ 1-η →
    (L:ℝ)*p*(4*sizeAt m (ratio m k p-1+γ)) ≤ sizeAt m (-γ)
  tiny : sizeAt m (-γ) < 1/2
  need : 2*allowance m (sizeAt m a) ≤ sizeAt m (a+η-1)
  gain : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ sizeAt m (η-3*γ) →
    sizeAt m (a+η-1) ≤ sizeAt m (a+2*η-1)/(8*(L:ℝ))

variable {x a b η γ τ : ℝ} {M K P : ℕ → ℕ}

theorem prime_limits (hr : Regime M K x) (hb : Tendsto (fun i => ratio (M i) (K i) (P i))
    atTop (𝓝 b)) (ha : 0 < a) (ha' : a < 1) (hab : a < b-3*η)
    (hx : x/a < b) (hη : 0 < η) (hv : 0 < 1-η)
    (hbv : ∀ᶠ i in atTop, ratio (M i) (K i) (P i) ≤ 1-η) (h : Threshold x a b η τ γ) :
    ∀ᶠ i in atTop, ∀ n, InBlock (M i) n → FirstMissing (M i) (K i) n (P i) (1-η) →
      PrimeLimits (M i) n (K i) (stride (M i) (K i) a) (P i) a η τ γ := by
  have hm := hr.blocks
  have hc := (vanish_rate (neg_neg_of_pos h.gamma)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [finite_limits hr hb ha ha' hab hx hη hv hbv h,hm.eventually hc,
    hm.eventually (pair_decay h.gamma),hm.eventually (tail_step h.gamma),
    hm.eventually (tail_factor h.gamma),hm.eventually (correction_slot h.gamma),
    hm.eventually (smooth_saving h.gamma),hm.eventually (correction_slot hη),
    (hb.sub_const τ).eventually_const_lt h.kept,sixty hr hb ha hη hv hbv h]
    with i hi hc hd ht hf hs hg hn hu hl
  intro n hn' hp
  refine ⟨hi _ hn' hp,hs,hf,h.tau,hu.le,hl,(ht _ _ h.range).2,fun L => hd L _ _ _,hc,?_,
    fun L => hg L a η⟩
  rw [show a+η-1 = a-1+η by ring]
  exact hn a

end
end Arithmetic.ContinuousTime
