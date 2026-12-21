import Arithmetic.OddPrimes

/-! Formula (10), with the original real parameter and either endpoint
comparison. No second prime-number estimate is assumed. -/
namespace Arithmetic.PrimeWeight
open Filter Finset
open scoped Topology ArithmeticFunction
noncomputable section

def weightLevel (d : ℕ) := (d.totient:ℝ) / Real.log d.minFac

def index (strict : Bool) (y : ℝ) :=
  (powers 1 (1/y)).filter fun d => ¬2 ∣ d ∧ (strict = true → weightLevel d < y)

def W (strict : Bool) (y : ℝ) := ∑ d ∈ index strict y, Real.log d.minFac

variable {d : ℕ} {y c : ℝ} {strict : Bool}

theorem mem_index (hy : 0 < y) : d ∈ index strict y ↔
    IsPrimePow d ∧ ¬2 ∣ d ∧ (if strict then weightLevel d < y else weightLevel d ≤ y) := by
  rw [index,mem_filter,mem_powers (by positivity)]
  have he (hd : IsPrimePow d) : 1/y ≤ score 1 d ↔ weightLevel d ≤ y := by
    have hl := Real.log_pos (by exact_mod_cast (Nat.minFac_prime hd.ne_one).one_lt :
      (1:ℝ) < d.minFac)
    rw [score,Nat.cast_one,one_mul,div_le_div_iff₀ hy
      (by exact_mod_cast Nat.totient_pos.mpr hd.pos),weightLevel,div_le_iff₀ hl,one_mul,mul_comm]
  constructor
  · rintro ⟨⟨hd,h⟩,ho,hs⟩
    refine ⟨hd,ho,?_⟩
    split_ifs with hs'
    · exact hs hs'
    · exact (he hd).mp h
  · rintro ⟨hd,ho,h⟩
    cases strict <;> simp only [Bool.false_eq_true,if_false,if_true] at h
    · exact ⟨⟨hd,(he hd).mpr h⟩,ho,by simp⟩
    · exact ⟨⟨hd,(he hd).mpr h.le⟩,ho,fun _ => h⟩

theorem W_mass (strict : Bool) (y : ℝ) : W strict y = mass (index strict y) := by
  exact sum_congr rfl fun _ hd => by
    rw [ArithmeticFunction.vonMangoldt_apply,if_pos (powers_primePow (mem_filter.mp hd).1)]

theorem prime_level (hp : d.Prime) : weightLevel d = level d := by
  rw [weightLevel,hp.minFac_eq,Nat.totient_prime hp,Nat.cast_pred hp.pos,level]

theorem power_level (hd : IsPrimePow d) : level d ≤ weightLevel d := by
  by_cases hp : d.Prime
  · exact (prime_level hp).symm.le
  obtain ⟨p,i,hp',rfl⟩ := power_cases hd
  have hi : 2 ≤ i+1 := by
    by_contra! h
    exact hp (by simpa [show i = 0 by omega] using hp')
  have hl := Real.log_pos (by exact_mod_cast hp'.one_lt : (1:ℝ) < p)
  have he : (↑(p^(i+1):ℕ):ℝ) ≤ ((i+1:ℕ):ℝ) * ((p^(i+1)).totient:ℝ) := by
    exact_mod_cast (twice_totient hd).trans (Nat.mul_le_mul_right _ hi)
  rw [level,weightLevel,minFac_pow_succ hp',Nat.cast_pow,Real.log_pow,
    div_le_div_iff₀ (by positivity) hl,← mul_assoc,mul_comm _ (↑(i+1:ℕ):ℝ)]
  apply mul_le_mul_of_nonneg_right _ hl.le
  rw [Nat.cast_pow] at he
  linarith

theorem inside (hy : 0 < y) (hd : d ∈ index strict y) : 1 < (d:ℝ) ∧ level d ≤ y := by
  obtain ⟨hp,_,he⟩ := (mem_index hy).mp hd
  exact ⟨by exact_mod_cast hp.one_lt,(power_level hp).trans
    (by split_ifs at he; exact he.le; exact he)⟩

theorem higher_bound (strict : Bool) :
    ∀ᶠ y in atTop, mass ((index strict y).filter fun d => ¬d.Prime) ≤
      2 * Real.sqrt (boundary y) * Real.log (boundary y) := by
  filter_upwards [greatest,eventually_gt_atTop (0:ℝ),eventually_ge_atTop (level 4)] with y h hy hh
  have he : 4 ≤ boundary y := h.2 ⟨by norm_num,hh⟩
  refine le_trans (mass_mono ?_) (small_cost he)
  intro d hd
  obtain ⟨hd,hp⟩ := mem_filter.mp hd
  exact higher_small ((mem_index hy).mp hd).1 hp (h.2 (inside hy hd))

theorem lower (strict : Bool) (hc : 0 < c) (h : c < 1) :
    ∀ᶠ y in atTop, bases (c*growth y) ⊆ index strict y := by
  filter_upwards [lower_scale hc h,eventually_gt_atTop (0:ℝ)] with y he hy
  intro p hp
  obtain ⟨hp,hq,ho⟩ := mem_filter.mp hp
  have hh : weightLevel p < y := by
    rw [prime_level hq]
    exact (level_strict.monotoneOn (by change (1:ℝ) < p; exact_mod_cast hq.one_lt : (p:ℝ) ∈ Set.Ioi 1) he.1
      ((mem_through (by linarith [he.1])).mp hp)).trans_lt he.2
  exact (mem_index hy).mpr ⟨hq.isPrimePow,ho,by split_ifs; exact hh; exact hh.le⟩

theorem upper (strict : Bool) (hc : 1 < c) :
    ∀ᶠ y in atTop, index strict y ⊆ throughReal (c*growth y) := by
  filter_upwards [upper_scale hc,eventually_gt_atTop (0:ℝ)] with y he hy
  intro d hd
  obtain ⟨hh,h'⟩ := inside hy hd
  exact (mem_through (by linarith [he.1])).mpr ((level_strict.lt_iff_lt hh
    (by change 1 < c*growth y; linarith [he.1])).mp (h'.trans_lt he.2)).le

theorem rescale {f : ℝ → ℝ} (hf : Tendsto (fun x => f x/x) atTop (𝓝 1)) (hc : 0 < c) :
    Tendsto (fun y => f (c*growth y) / growth y) atTop (𝓝 c) := by
  have ht := growth_atTop.const_mul_atTop hc
  have he := (hf.comp ht).mul_const c
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [growth_atTop.eventually_gt_atTop 0] with y hy
  dsimp only [Function.comp_apply]
  field_simp
  ring

theorem asymptotic (strict : Bool) : Tendsto (fun y => W strict y / (y*Real.log y)) atTop
    (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨c,hc,h⟩ := exists_between (max_lt hl (show (0:ℝ) < 1 from zero_lt_one))
    obtain ⟨hlc,hc0⟩ := max_lt_iff.mp hc
    filter_upwards [lower strict hc0 h,(rescale bases_limit hc0).eventually_const_lt hlc,
      growth_atTop.eventually_gt_atTop 0] with y he hg hy
    rw [W_mass]
    exact hg.trans_le (div_le_div_of_nonneg_right (mass_mono he) hy.le)
  · intro u hu
    obtain ⟨c,hc,h⟩ := exists_between hu
    filter_upwards [upper strict hc,(rescale through_limit (zero_lt_one.trans hc)).eventually_lt_const h,
      growth_atTop.eventually_gt_atTop 0] with y he hg hy
    rw [W_mass]
    exact (div_le_div_of_nonneg_right (mass_mono he) hy.le).trans_lt hg

end
end Arithmetic.PrimeWeight
