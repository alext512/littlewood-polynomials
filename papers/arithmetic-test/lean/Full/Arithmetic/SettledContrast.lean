import Arithmetic.RunSound
import Arithmetic.Contrasts

/-! Disagreement between flags survives the removal of both the exceptional
set of Theorem 2 and a fixed initial interval. -/
namespace Arithmetic.Paper
open Finset Filter Machine
open scoped Classical Topology
noncomputable section

def SettledContrast (n : ℕ) : Prop :=
  4 ≤ n ∧ flagged n = false ∧
  ∃ k, 0 < k ∧ Even k ∧ IsGreatest {j | Request n j false} k ∧
    ExactRequest n k false ∧ ¬Request n k true ∧
    answer n k false = some true ∧ answer n k true = some false

def settled (Y : ℝ) := (Icc 4 ⌊Y⌋₊).filter SettledContrast

theorem contrast_cover :
    ∃ B : ℕ, ∀ Y : ℝ, (contrasts Y).card ≤ B + (cumulative Y).card + (settled Y).card := by
  obtain ⟨B,hB,h⟩ := Machine.simultaneous
  refine ⟨B,fun Y => ?_⟩
  have hh : contrasts Y ⊆ (range B ∪ cumulative Y) ∪ settled Y := by
    intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    have hu := (mem_Icc.mp hn).2
    by_cases hlt : n < B
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr hlt))
    have hle := le_of_not_gt hlt
    have hl := hB.trans hle
    have hm : 2 ≤ ell n := Nat.le_log_of_pow_le (by decide) hl
    have hb := block_log (show 0 < n by omega)
    cases hf : flagged n
    · obtain ⟨k,hk,he,hmax,hex,hno⟩ := hc
      obtain ⟨_,hgo,_⟩ := h _ hle hf k hk false
      obtain ⟨_,_,hstop⟩ := h _ hle hf k hk true
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,hl,hf,k,hk,he,hmax,hex,hno,
        hgo.mpr hex,hstop.mpr hno⟩)
    · exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩,(Machine.flagged_iff hm hb).mp hf⟩))
  apply (card_le_card hh).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_right ((card_union_le _ _).trans (by rw [card_range])) _

theorem loss_budget (B : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, B + Y^((1:ℝ)/4) ≤ c*Y/Real.log Y := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop (B:ℝ),
    h.eventually_lt_const (half_pos hc)] with Y hY hb hh
  have hy : 0 < Y := zero_lt_one.trans hY
  have he : Real.log Y ≤ c/2 * Y^((3:ℝ)/4) := (div_lt_iff₀ (by positivity)).mp hh |>.le
  rw [le_div_iff₀ (Real.log_pos hY)]
  calc
    _ ≤ (2*Y^((1:ℝ)/4)) * (c/2 * Y^((3:ℝ)/4)) :=
      mul_le_mul (by linarith) he (Real.log_pos hY).le (by positivity)
    _ = c * (Y^((1:ℝ)/4) * Y^((3:ℝ)/4)) := by ring
    _ = _ := by rw [← Real.rpow_add hy,show (1:ℝ)/4+3/4 = 1 by norm_num,Real.rpow_one]

theorem settled_density :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * Y / Real.log Y ≤ ((settled Y).card:ℝ) := by
  obtain ⟨c,hc,H⟩ := contrast_density
  obtain ⟨B,hB⟩ := contrast_cover
  obtain ⟨Y₀,_,hY⟩ := (two (1/8) (by norm_num)).2
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [H,loss_budget B (half_pos hc),eventually_ge_atTop Y₀] with Y hl hc' hy
  have hu := (hY _ hy).1
  rw [show (1:ℝ)/8+1/8 = 1/4 by norm_num] at hu
  have he : ((contrasts Y).card:ℝ) ≤ B + ((cumulative Y).card:ℝ) + ((settled Y).card:ℝ) :=
    by exact_mod_cast hB Y
  have he' : c * Y / Real.log Y = 2 * (c/2 * Y / Real.log Y) := by ring
  linarith only [he,hl,hu,hc',he']

end
end Arithmetic.Paper
