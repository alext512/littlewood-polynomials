import Arithmetic.Probe

/-! Locating a short packet near a maximizer, including both endpoints. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

def probeLen (s D : ℕ) := s / (1024*D^4)
def condition (D : ℕ) := 4096 * (D:ℝ)^4
def spacious (s D : ℕ) := 1024*D^7 ≤ s

variable {ι : Type} [Fintype ι] {D b s t i : ℕ} {x : ℝ} {Q : ι → ℂ[X]}

theorem smoothCost_le (hD : 0 < D) : smoothCost D ≤ 48*(D:ℝ)^3 := by
  have he : (1:ℝ) ≤ D := by exact_mod_cast hD
  calc _
      ≤ 4 * (3*(D:ℝ)) * (2*(D:ℝ))^2 := by unfold smoothCost; gcongr <;> linarith
    _ = _ := by ring

theorem spacious.pos (hs : spacious s D) (hD : 0 < D) : 0 < s :=
  lt_of_lt_of_le (by positivity) hs

theorem spacious.large (hs : spacious s D) (hD : 0 < D) : D^3 ≤ probeLen s D :=
  (Nat.le_div_iff_mul_le (by positivity : 0 < 1024*D^4)).mpr
    (by rw [show D^3*(1024*D^4)=1024*D^7 by ring]; exact hs)

theorem probeLen_le (s D : ℕ) : 1024*D^4*probeLen s D ≤ s := Nat.mul_div_le _ _

theorem spacious.pay (hs : spacious s D) (hD : 0 < D) :
    2*(s:ℝ) ≤ condition D * probeLen s D := by
  have h0 := Nat.mod_add_div s (1024*D^4)
  change s % (1024*D^4) + 1024*D^4 * probeLen s D = s at h0
  have he := Nat.mod_lt s (by positivity : 0 < 1024*D^4)
  have hb : 1 ≤ probeLen s D := (pow_pos hD 3).trans_le (hs.large hD)
  have hh : 1024*D^4 ≤ 1024*D^4*probeLen s D := Nat.le_mul_of_pos_right _ hb
  unfold condition
  exact_mod_cast (show 2*s ≤ 4096*D^4*probeLen s D by linarith)

theorem probeLen_short (hD : 0 < D) (hb : 0 < b) (he : 1024*D^4*b ≤ s) : 2*b < s := by
  have ht := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 1024 (show 1 ≤ D^4 from pow_pos hD _))
  omega

theorem probe_site (he : 2*b < s) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ t, t+2*b < s ∧ ∀ j ≤ 2*b,
      |Margin.node s (t+j)-x| ≤ (2*(b:ℝ)+1)/s := by
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let a := ⌊x*(s:ℝ)⌋₊
  let t := min a (s-(2*b+1))
  have hl : (t:ℝ) ≤ x*s :=
    le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (mul_nonneg hx.1 hs.le))
  have hu : x*s ≤ (t:ℝ)+(2*b+1) := by
    rcases le_total a (s-(2*b+1)) with ha|ha
    · have hq : x*s < (a:ℝ)+1 := Nat.lt_floor_add_one _
      rw [show t = a from min_eq_left ha]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    · have ht : t + (2*b+1) = s := by unfold t; rw [min_eq_right ha]; omega
      have hh : (t:ℝ)+(2*b+1) = s := by exact_mod_cast ht
      rw [hh]
      exact mul_le_of_le_one_left hs.le hx.2
  have hb : t ≤ s-(2*b+1) := min_le_right _ _
  refine ⟨t,by omega,?_⟩
  intro j hj
  have ht : (j:ℝ) ≤ 2*b := by exact_mod_cast hj
  rw [Margin.node,Nat.cast_add,div_sub' hs.ne',abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

theorem column_max [Nonempty ι] (Q : ι → ℂ[X]) :
    ∃ i x, x ∈ Set.Icc (0:ℝ) 1 ∧ ∀ j, OnUnit (Q j) ‖eval (x:ℂ) (Q i)‖ := by
  have hex (i : ι) : ∃ t ∈ Set.Icc (0:ℝ) 1,
      IsMaxOn (fun t : ℝ => ‖eval (t:ℂ) (Q i)‖) (Set.Icc (0:ℝ) 1) t := by
    exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
      (((Q i).continuous.comp Complex.continuous_ofReal).norm.continuousOn)
  choose x hx hh using hex
  obtain ⟨i,_,hw⟩ := exists_max_image univ (fun j => ‖eval (x j:ℂ) (Q j)‖) univ_nonempty
  exact ⟨i,x i,hx i,fun j _ ht => (hh j ht).trans (hw j (mem_univ _))⟩

end
end Arithmetic
