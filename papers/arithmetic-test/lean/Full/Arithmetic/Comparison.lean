import Arithmetic.Quarter

/-! The limiting comparison (69) as a second check on the optimization,
including its equality requirements. Each choice of η may use its own
subsequence of blocks. -/
namespace Arithmetic
open Filter
open scoped Topology
noncomputable section

structure Comparison (x c η b : ℝ) : Prop where
  lower : x ≤ b
  upper : b ≤ 1-η
  trivial : factorExponent x b (1-η) + c ≤ 1
  spacing : ∀ a : ℝ, 0 < a → a < b-3*η →
    factorExponent x b (1-η) + c ≤ max (x/a) (2*a-1+4*η)

structure LimitComparison (x c b : ℝ) : Prop where
  lower : x < b
  upper : b ≤ 1
  trivial : x/b+c ≤ 1
  spacing : ∀ a : ℝ, x < a → a < b → x/b+c ≤ max (x/a) (2*a-1)

variable {a b c x η : ℝ} {M K P : ℕ → ℕ} {R : ℕ → Bool} {E B : ℕ → ℝ}

theorem GapGroup.comparison (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hx : 0 < x) (hb : 0 < b) (hη : 0 < η) (hη' : η < 1-x) (hηc : η < c) :
    Comparison x c η b := by
  have ht := g.trivial h hb (by linarith)
  have he := factor_close (b := b) hη (show x < 1-η by linarith) (by linarith)
  have hl : x < b := (div_lt_one hb).mp (by linarith)
  refine ⟨hl.le,le_of_tendsto g.limit g.upper,ht,?_⟩
  intro a ha hab
  by_contra! h'
  obtain ⟨θ,hθ,hθ'⟩ := exists_between h'
  exact (not_le_of_gt hθ') (g.spacing h hη hη' ha hab hθ (hθ'.trans_le ht))

theorem Comparison.limit (hx : 0 < x) (hc : 0 < c)
    (he : Tendsto E atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ᶠ i in atTop, Comparison x c (E i) (B i)) :
    LimitComparison x c b := by
  have hl := ge_of_tendsto hb (h.mono fun _ hi => hi.lower)
  have hb0 := hx.trans_le hl
  have hv := he.const_sub 1
  rw [sub_zero] at hv
  have hu := le_of_tendsto_of_tendsto hb hv (h.mono fun _ hi => hi.upper)
  have hf := (((tendsto_const_nhds (x := x)).div hb hb0.ne').sub
    ((tendsto_const_nhds (x := x)).div hv one_ne_zero)).const_add x
  have ht := hf.add_const c
  rw [div_one,add_sub_cancel] at ht
  have hq := le_of_tendsto ht (h.mono fun _ hi => hi.trivial)
  have hl' : x < b := (div_lt_one hb0).mp (by linarith)
  refine ⟨hl',hu,hq,?_⟩
  intro a ha hab
  have h₁ := hb.sub (he.const_mul 3)
  rw [mul_zero,sub_zero] at h₁
  have h₂ := (tendsto_const_nhds (x := x/a)).max ((he.const_mul 4).const_add (2*a-1))
  rw [mul_zero,add_zero] at h₂
  apply le_of_tendsto_of_tendsto ht h₂
  filter_upwards [h,h₁.eventually_const_lt hab] with i hi h'
  exact hi.spacing a (hx.trans ha) h'

theorem Regime.limiting_group (h : Regime M K x) (hc : ManyGaps M K R c) (hc0 : 0 < c) :
    ∃ b : ℝ, LimitComparison x c b := by
  have hx := h.nonzero hc hc0
  have ht := h.forced_exponent hc
  let w := min (1-x) (x*c/8)
  have hw : 0 < w := lt_min (by linarith) (by positivity)
  have hw' : w ≤ 1-x := min_le_left _ _
  have hw'' : w ≤ x*c/8 := min_le_right _ _
  have hwc : w < c := by linarith [mul_lt_mul_of_pos_right (show x < 1 by linarith) hc0]
  let E := fun i : ℕ => w / ((i:ℝ)+2)
  have he : Tendsto E atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun i : ℕ => show (i:ℝ) ≤ (i:ℝ)+2 by linarith)
      tendsto_natCast_atTop_atTop).const_div_atTop w
  have hs : ∀ i, ∃ b : ℝ, Comparison x c (E i) b := by
    intro i
    have he0 : 0 < E i := by unfold E; positivity
    have hew : E i < w :=
      (div_lt_iff₀ (by positivity : 0 < (i:ℝ)+2)).mpr
        (by nlinarith [mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) i)])
    have hv := hew.trans_le hw'
    obtain ⟨b,σ,P,hb,_,hσ,g⟩ := h.extract_group hc hx (show x < 1-E i by linarith)
    exact ⟨b,g.comparison (h.subseq hσ) hx hb he0 hv (hew.trans hwc)⟩
  choose B hB using hs
  have hs' : ∀ i, B i ∈ Set.Icc x 1 := fun i =>
    ⟨(hB i).lower,(hB i).upper.trans (sub_le_self _ (by unfold E; positivity))⟩
  obtain ⟨b,_,σ,hσ,hb⟩ := isCompact_Icc.tendsto_subseq hs'
  exact ⟨b,Comparison.limit hx hc0 (he.comp hσ.tendsto_atTop) hb
    (Eventually.of_forall fun i => hB (σ i))⟩

end
end Arithmetic
