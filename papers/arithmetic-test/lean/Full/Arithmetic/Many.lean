import Arithmetic.Groups

/-! A sequence of requests can vary in both order and reflection flag.
Passing to a subsequence and losing a polynomial do not decrease the
asymptotic lower exponent. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

def ManyGaps (M K : ℕ → ℕ) (R : ℕ → Bool) (c : ℝ) :=
  Above M (fun i => ((gaps (M i) (K i) (R i)).card:ℝ)) c

structure GapGroup (M K P : ℕ → ℕ) (R : ℕ → Bool) (v b c : ℝ) : Prop where
  upper : ∀ᶠ i in atTop, ratio (M i) (K i) (P i) ≤ v
  limit : Tendsto (fun i => ratio (M i) (K i) (P i)) atTop (𝓝 b)
  many : Above M (fun i => ((groupGaps (M i) (K i) (R i) (P i) v).card:ℝ)) c

variable {a b c u v x : ℝ} {M K P σ : ℕ → ℕ} {R : ℕ → Bool} {f g : ℕ → ℝ}

theorem Above.subseq (h : Above M f a) (hσ : Tendsto σ atTop atTop) :
    Above (M ∘ σ) (f ∘ σ) a := fun _ ha => hσ.eventually (h _ ha)

theorem Above.of_poly (h : Above M f a) (hm : Tendsto M atTop atTop)
    (d : ℕ) (hh : ∀ᶠ i in atTop, f i ≤ (M i:ℝ)^d * g i) :
    Above M g a := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  filter_upwards [h _ hc',hh,(growth_poly hm d).bound _ (sub_pos.mpr hc),
    hm.eventually_gt_atTop 0] with i hi he hu hm'
  have hm0 : (0:ℝ) < M i := by exact_mod_cast hm'
  apply le_of_mul_le_mul_left _ (pow_pos hm0 d)
  refine (mul_le_mul_of_nonneg_right hu (sizeAt_pos _ _).le).trans ?_
  rw [← sizeAt_add,sub_add_cancel]
  exact hi.trans he

theorem ManyGaps.subseq (h : ManyGaps M K R c) (hσ : Tendsto σ atTop atTop) :
    ManyGaps (M ∘ σ) (K ∘ σ) (R ∘ σ) c := Above.subseq h hσ

theorem many_iff (M K : ℕ → ℕ) (R : ℕ → Bool) (c : ℝ) :
    ManyGaps M K R c ↔ ∀ d : ℝ, d < c → ∀ᶠ i in atTop,
      (block (M i):ℝ)^d ≤ ((gaps (M i) (K i) (R i)).card:ℝ) := by
  simp only [ManyGaps,Above,sizeAt_eq]

theorem Regime.forced_exponent (h : Regime M K x) (hc : ManyGaps M K R c) :
    x+c ≤ 1 := by
  have hp : ∀ᶠ i in atTop, ∀ p ∈ forced (M i) (K i), Nat.Prime p := by
    filter_upwards [h.large,h.orders] with i hm hk
    exact over_prime hm hk.2 _
  have hl := product_limit hp h.forced_limit
  have hf := above_log h.blocks (hp.mono fun _ hi => by exact_mod_cast primeProduct_pos hi) hl
  refine (hf.mul hc).compare ((growth_block M).const_mul h.blocks
    (by norm_num : (0:ℝ) ≤ 2)) h.blocks ?_
  filter_upwards [h.large,h.orders] with i hm hk
  exact forced_count hm hk.2 _

theorem Regime.nonzero (h : Regime M K x) (hc : ManyGaps M K R c) (hc0 : 0 < c) : 0 < x := by
  by_contra! h0
  have he := le_antisymm h0 h.nonneg
  subst x
  have hx := h.forced_exponent hc
  have ht := h.direct (a := c/4) (θ := c/2) (by linarith) (by linarith)
    (by rw [zero_div]; linarith) (by linarith)
  have hj := h.stride_growth (a := c/4) (by linarith) (by linarith)
  rw [zero_div] at hj
  have hs := (hj.enlarge (show 0 ≤ c/2 by linarith)).add (growth_size M _) h.blocks
  have he' : c ≤ c/2 := Above.compare hc
    (hs.const_mul h.blocks (by norm_num : (0:ℝ) ≤ 2)) h.blocks
    (ht.mono fun _ hi => direct_count _ _ _ _ _ hi)
  linarith

end
end Arithmetic
