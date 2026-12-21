import Arithmetic.Many

/-! Compactness is applied twice. The second extraction holds x and c
fixed. The first missing prime already lies in the band (x/3,v]. -/
namespace Arithmetic
open Filter Finset
open scoped Topology Classical
noncomputable section

variable {a b c u v x : ℝ} {M K P : ℕ → ℕ} {R : ℕ → Bool}

theorem extract_regime (hm : Tendsto M atTop atTop)
    (hk : ∀ᶠ i in atTop, 0 < K i ∧ K i ≤ cap (M i)) :
    ∃ x : ℝ, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ Regime (M ∘ σ) (K ∘ σ) x := by
  have hh : ∀ᶠ i in atTop, intensity (M i) (K i) ∈ Set.Icc (0:ℝ) 24 := by
    filter_upwards [hm.eventually (eventually_ge_atTop 4),hk] with i hi h
    exact intensity_range hi h.2
  obtain ⟨x,_,σ,hs,hl⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  exact ⟨x,σ,hs.tendsto_atTop,hm.comp hs.tendsto_atTop,hs.tendsto_atTop.eventually hk,hl⟩

theorem counter_regime (h : ¬ PerRequest a) :
    ∃ c : ℝ, a < c ∧ ∃ (M K : ℕ → ℕ) (R : ℕ → Bool) (x : ℝ), Regime M K x ∧ ManyGaps M K R c := by
  unfold PerRequest at h
  push_neg at h
  obtain ⟨η,hη,h⟩ := h
  obtain ⟨M,hm,hM⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push_neg at hM
  choose K hk0 hk R he using hM
  have hc : ManyGaps M K R (a+η) := by
    intro b hb
    refine Eventually.of_forall fun i => (sizeAt_mono (M i) hb.le).trans ?_
    rw [sizeAt_eq]
    exact (he i).le
  obtain ⟨x,σ,hσ,hr⟩ := extract_regime (K := K) hm
    (Eventually.of_forall fun i => ⟨hk0 i,hk i⟩)
  exact ⟨a+η,by linarith,_,_,_,x,hr,hc.subseq hσ⟩

theorem Regime.extract_group (h : Regime M K x) (hc : ManyGaps M K R c)
    (hx : 0 < x) (hv : x < v) :
    ∃ (b : ℝ) (σ P : ℕ → ℕ), 0 < b ∧ b ≤ v ∧ Tendsto σ atTop atTop ∧
      GapGroup (M ∘ σ) (K ∘ σ) P (R ∘ σ) v b c := by
  have h₀ : 0 < x/3 := by positivity
  have h₁ : 1 < x/(x/3) - x/v := by
    have hh := (div_lt_one (hx.trans hv)).mpr hv
    rw [show x/(x/3) = 3 by field_simp]
    linarith
  have hf := h.first_missing h₀ (by linarith : x/3 ≤ v) h₁
  have hh : ∀ᶠ i in atTop, ∃ p ∈ primeBand (M i) (K i) (x/3) v,
      ((gaps (M i) (K i) (R i)).card:ℝ) ≤
        (M i:ℝ)^5*(groupGaps (M i) (K i) (R i) p v).card := by
    filter_upwards [h.large,h.orders,hf] with i hm hk hi
    exact largest_group hm.room hk.2 _ hi
  obtain ⟨τ,hτ,hp⟩ := frequently_iff_seq_forall.mp hh.frequently
  choose P hP hg using hp
  have hr (i : ℕ) : ratio (M (τ i)) (K (τ i)) (P i) ∈ Set.Icc (x/3) v :=
    ⟨(mem_primeBand.mp (hP i)).2.2.1.le,(mem_primeBand.mp (hP i)).2.2.2⟩
  obtain ⟨b,hb,σ,hs,hl⟩ := isCompact_Icc.tendsto_subseq hr
  have hu := Above.of_poly (hc.subseq hτ) (h.blocks.comp hτ) 5 (Eventually.of_forall hg)
  exact ⟨b,τ ∘ σ,P ∘ σ,h₀.trans_le hb.1,hb.2,hτ.comp hs.tendsto_atTop,
    Eventually.of_forall fun i => (hr (σ i)).2,hl,hu.subseq hs.tendsto_atTop⟩

end
end Arithmetic
