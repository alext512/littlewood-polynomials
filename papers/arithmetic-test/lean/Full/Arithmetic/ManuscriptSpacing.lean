import Arithmetic.ManuscriptTransfer
import Arithmetic.Critical
import Arithmetic.SearchBand

/-! Equations (66)–(68) using the continuous transfer.
All subsequent estimates apply to arbitrary lower exponents. -/
namespace Arithmetic.ContinuousTime
open Filter Finset
open scoped Topology
noncomputable section

variable {a b θ c x η : ℝ} {M K P : ℕ → ℕ} {R : ℕ → Bool}

theorem sixty_six (h : Regime M K x) (hc : ManyGaps M K R c) (hc0 : 0 < c) :
    0 < x ∧ c ≤ 1-x := by
  have ht := h.forced_exponent hc
  refine ⟨?_,by linarith⟩
  by_contra! h0
  have he := le_antisymm h0 h.nonneg
  subst x
  have hu := direct_transfer h (a:=c/4) (θ:=c/2) (by linarith) (by linarith)
    (by rw [zero_div]; linarith) (by linarith)
  have hj := h.stride_growth (a:=c/4) (by linarith) (by linarith)
  rw [zero_div] at hj
  have hs := (hj.enlarge (show 0 ≤ c/2 by linarith)).add (growth_size M _) h.blocks
  have hh : c ≤ c/2 := Above.compare hc
    (hs.const_mul h.blocks (by norm_num : (0:ℝ) ≤ 2)) h.blocks
    (hu.mono fun _ hi => direct_count _ _ _ _ _ hi)
  linarith

theorem sixty_seven (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hx : 0 < x) (hc : 0 < c) (hb : 0 < b) (hη : 0 < η) (hη' : η < 1-x)
    (hηc : η < x*c/8) :
    factorExponent x b (1-η) = x/b-x*η/(1-η) ∧ c ≤ 1-factorExponent x b (1-η) ∧
      x/b < 1-c+η ∧ x*c/2 ≤ b-x ∧ 3*η < x*c/2 := by
  have hv : 0 < 1-η := by linarith
  have ht := g.trivial h hb (by linarith)
  have he := factor_close (b:=b) hη (by linarith : x < 1-η) hv
  have hg : x/b < 1-c+η := by linarith
  have hh : η < c/2 := by linarith [mul_lt_mul_of_pos_right (show x < 1 by linarith) hc]
  have hl : x < b := (div_lt_one hb).mp (by linarith)
  refine ⟨?_,by linarith,hg,?_,by linarith⟩
  · have h₁ : x*η/(1-η) = x/(1-η)-x := by field_simp; ring
    rw [h₁,factorExponent]
    ring
  · have h₁ := (div_lt_iff₀ hb).mp hg
    linarith only [h₁,mul_lt_mul_of_pos_right hh hb,mul_lt_mul_of_pos_right hl hc]

theorem sixty_eight (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hη : 0 < η) (hη' : η < 1-x) (ha : 0 < a) (hab : a < b-3*η)
    (hlt : max (x/a) (2*a-1+4*η) < θ) (ht : θ < 1) :
    factorExponent x b (1-η) + c ≤ θ := by
  have hbv := le_of_tendsto g.limit g.upper
  have ha' : a < 1 := by linarith
  have hg := manuscript_group h hη hη' g.limit g.upper ha hab hlt ht
  have hj := (h.stride_growth ha ha').enlarge (max_lt_iff.mp hlt).1.le
  have hf := (hj.add (growth_size M θ) h.blocks).const_mul h.blocks (by norm_num : (0:ℝ) ≤ 2)
  refine (g.lower h (by linarith) (by linarith)).compare hf h.blocks ?_
  filter_upwards [h.large,h.orders,(eps_zero.comp h.blocks).eventually_lt_const ha,
    g.limit.eventually_const_lt (show a < b by linarith),hg] with i hm hk h0 hp he
  exact group_count hm hk.1 hk.2 h0.le ha'.le hp.le (R i) he

theorem compare_group (g : GapGroup M K P R (1-η) b c) (h : Regime M K x)
    (hx : 0 < x) (hc : 0 < c) (hb : 0 < b) (hη : 0 < η) (hη' : η < 1-x)
    (hηc : η < x*c/8) : Comparison x c η b := by
  obtain ⟨_,hg,_,hl,_⟩ := sixty_seven g h hx hc hb hη hη' hηc
  have ht : factorExponent x b (1-η) + c ≤ 1 := by linarith only [hg]
  refine ⟨by linarith [mul_pos hx hc],le_of_tendsto g.limit g.upper,ht,?_⟩
  intro a ha hab
  by_contra! he
  obtain ⟨θ,hθ,hθ'⟩ := exists_between he
  exact (not_le_of_gt hθ') (sixty_eight g h hη hη' ha hab hθ (hθ'.trans_le ht))

end
end Arithmetic.ContinuousTime
