import Arithmetic.ManuscriptSpacing
import Arithmetic.ManuscriptOne

/-! The simultaneous eighth exponent using the projected residue argument
and the actual limiting comparison. Both main theorem proofs use the
classical kernel and the same arithmetic definitions. -/
namespace Arithmetic.ContinuousTime
open Filter Finset
open scoped Topology
noncomputable section

variable {b c x : ℝ} {M K : ℕ → ℕ} {R : ℕ → Bool}

theorem sixty_nine (h : Regime M K x) (hc : ManyGaps M K R c) (hc0 : 0 < c) :
    0 < x ∧ ∃ b : ℝ, LimitComparison x c b := by
  obtain ⟨hx,ht⟩ := sixty_six h hc hc0
  let w := min (1-x) (x*c/8)
  have hw : 0 < w := lt_min (by linarith) (by positivity)
  have hw' : w ≤ 1-x := min_le_left _ _
  have hw'' : w ≤ x*c/8 := min_le_right _ _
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
    exact ⟨b,compare_group g (h.subseq hσ) hx hc0 hb he0 hv (hew.trans_le hw'')⟩
  choose B hB using hs
  have hs' : ∀ i, B i ∈ Set.Icc x 1 := fun i =>
    ⟨(hB i).lower,(hB i).upper.trans (sub_le_self _ (by unfold E; positivity))⟩
  obtain ⟨b,_,σ,hσ,hb⟩ := isCompact_Icc.tendsto_subseq hs'
  exact ⟨hx,b,Comparison.limit hx hc0 (he.comp hσ.tendsto_atTop) hb
    (Eventually.of_forall fun i => hB (σ i))⟩

theorem seventy (h : Regime M K x) (hc : ManyGaps M K R c) (hc0 : 0 < c) :
    c ≤ 1/8-2*(balancing x-3/4)^2 ∧
    (c = 1/8 → x = 3/8 ∧ ∃ b, LimitComparison x c b ∧ b = 1) := by
  obtain ⟨hx,b,hb⟩ := sixty_nine h hc hc0
  have ht := hb.square hx hc0
  have he : x ≤ x/b := (le_div_iff₀ (hx.trans hb.lower)).mpr
    (mul_le_of_le_one_right hx.le hb.upper)
  refine ⟨by linarith,?_⟩
  intro h'
  subst c
  obtain ⟨hx',hb'⟩ := hb.critical hx
  exact ⟨hx',b,hb,hb'⟩

theorem uniform_eighth : PerRequest (1/8) := by
  by_contra h
  obtain ⟨c,hc,M,K,R,x,hr,he⟩ := counter_regime h
  have hh := (seventy hr he (by linarith)).1
  linarith [sq_nonneg (balancing x-3/4)]

theorem counts : ∀ᶠ m : ℕ in atTop, CountsAt m :=
  Grid.strict_uniform.mono fun _ h n k r hn hk a ha G hg => (h n k r hn hk a ha G hg).le

theorem manuscript_two :
    ByBlock exceptions (1/8) ∧ UpTo through (1/8) ∧ UpTo holesThrough (1/8) ∧
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, InBlock m n → n ∉ exceptions m → Decides m n := by
  have hb := uniform_eighth.simultaneous
  exact ⟨hb,through_le hb (by norm_num),holes_le counts hb (by norm_num),decisions counts⟩

end
end Arithmetic.ContinuousTime
