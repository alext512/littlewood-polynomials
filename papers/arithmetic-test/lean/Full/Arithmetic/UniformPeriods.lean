import Arithmetic.Quarter

/-! Compactness upgrades (41) to a single threshold for every pair
of parameters in the stated ranges, including k tending slowly to infinity. -/
namespace Arithmetic
open Filter Finset
open scoped Topology
noncomputable section

theorem forty_one (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 0 < k → k ≤ cap m → ∀ a : ℝ, 1/8 ≤ a → a ≤ 7/8 →
      |Real.log (mandatory m k) / scale m - intensity m k| < η ∧
      |Real.log (ordinary m k a) / scale m - intensity m k / a| < η := by
  by_contra he
  obtain ⟨M,hm,hM⟩ := frequently_iff_seq_forall.mp (not_eventually.mp he)
  push_neg at hM
  choose K hk0 hk A ha₁ ha₂ hbad using hM
  obtain ⟨x,σ,hσ,hr⟩ := extract_regime (K := K) hm
    (Eventually.of_forall fun i => ⟨hk0 i,hk i⟩)
  have he' (i : ℕ) : (A ∘ σ) i ∈ Set.Icc (1/8:ℝ) (7/8) := ⟨ha₁ _, ha₂ _⟩
  obtain ⟨a,ha,τ,hτ,ht⟩ := isCompact_Icc.tendsto_subseq he'
  have hu := hr.subseq hτ.tendsto_atTop
  have ha0 : 0 < a := by linarith [ha.1]
  have ha' : a < 1 := by linarith [ha.2]
  have hl := (hu.mandatory_limit.sub hu.limit).abs
  have hw := ((hu.ordinary_limit ht ha0 ha').sub (hu.limit.div ht ha0.ne')).abs
  rw [sub_self,abs_zero] at hl hw
  obtain ⟨i,hi,hj⟩ := ((hl.eventually_lt_const hη).and (hw.eventually_lt_const hη)).exists
  exact (not_le_of_gt hj) (hbad (σ (τ i)) hi)

theorem mandatory_count {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (r : Bool) :
    mandatory m k * (gaps m k r).card ≤ 2 * block m := by
  have hs : ∀ n ∈ gaps m k r, InBlock m n ∧ mandatory m k ∣ n := by
    intro n hn
    obtain ⟨hn,ho,_⟩ := mem_gaps.mp hn
    exact ⟨hn,ho.mandatory_dvd hm hn⟩
  have hp : ∀ n ∈ gaps m k r, ∀ h : ℕ, mandatory m k ∣ h →
      (block m:ℝ) ≤ h → n+2*h ∉ gaps m k r := by
    intro n _ h _ hh hg
    have := (mem_gaps.mp hg).1.2
    have : block m ≤ h := by exact_mod_cast hh
    omega
  obtain ⟨hr,hu⟩ := count_rules (mandatory_pos hm k) (mandatory_pos hm k)
    (dvd_refl _) (by positivity) hs hp
  exact hr.divisor_bound hu

theorem forty :
    ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (r : Bool) (a : ℝ), 1/8 ≤ a → a ≤ 7/8 →
      ((gaps m k r).card:ℝ) ≤ min
        (2*((ordinary m k a:ℝ) + sizeAt m (a+2*eps m)) / (mandatory m k:ℝ))
        (2*(block m:ℝ) / (mandatory m k:ℝ)) := by
  filter_upwards [eventually_ge_atTop 2,ordinary_count] with m hm hc
  intro k r a ha ha'
  have hl : (0:ℝ) < mandatory m k := by exact_mod_cast mandatory_pos hm k
  rw [le_min_iff,le_div_iff₀ hl,le_div_iff₀ hl,mul_comm]
  exact ⟨hc k r a ha ha',by exact_mod_cast mandatory_count hm k r⟩

theorem quarter_choice {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 49/64) :
    let a := max (1/8) (Real.sqrt x)
    1/8 ≤ a ∧ a ≤ 7/8 ∧ max (x/a) a - x ≤ 1/4 := by
  let a := max (1/8) (Real.sqrt x)
  have hl : 1/8 ≤ a := le_max_left _ _
  have hhi : a ≤ 7/8 := max_le (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have hh : x/a ≤ a := (div_le_iff₀ (by linarith : 0 < a)).mpr
    (by rw [← sq]; exact (Real.sqrt_le_iff.mp (le_max_right (1/8) (Real.sqrt x))).2)
  refine ⟨hl,hhi,?_⟩
  change max (x/a) a - x ≤ _
  rw [max_eq_right hh, sub_le_iff_le_add]
  exact max_le (by linarith) (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (x-1/4)]⟩)

end
end Arithmetic
