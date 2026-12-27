import XII.Degrees
import Arithmetic.Higher

/-! Finite local weights c_s/h and the exact mixed-neighbor cutoff. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k s t P Q : ℕ}

def ratioK (n k : ℕ) := (k:ℝ) / Real.log n
def depth (n k s : ℕ) := score k s / Real.log n

theorem depth_eq (n k s : ℕ) : depth n k s = ratioK n k * rate s := by
  rw [depth,score_eq,ratioK,div_mul_eq_mul_div]

theorem rate_short (hs : IsPrimePow s) : rate s ≤ 1 :=
  (rate_le hs).trans (by linarith [Real.log_two_lt_d9])

theorem Range.ratio_pos (h : Range n k) : 0 < ratioK n k :=
  div_pos (by exact_mod_cast h.pos) h.log_pos

theorem Range.depth_pos (h : Range n k) (hs : IsPrimePow s) : 0 < depth n k s :=
  div_pos (score_pos h.pos hs) h.log_pos

theorem Range.depth_le (h : Range n k) (hs : IsPrimePow s) :
    depth n k s ≤ ratioK n k := by
  rw [depth_eq]
  exact mul_le_of_le_one_right h.ratio_pos.le (rate_short hs)

theorem Range.b_depth (h : Range n k) (hs : IsPrimePow s) :
    (b n k s:ℝ) ≤ 2 * depth n k s := by
  rw [depth,← mul_div_assoc,le_div_iff₀ h.log_pos]
  exact (h.b_est hs).le

theorem Range.depth_log (h : Range n k) (hs : IsPrimePow s) :
    depth n k s * (4+Real.log s) ≤ 16 * ratioK n k := by
  have ht := Nat.totient_pos.mpr hs.pos
  have hu : rate s * (4+Real.log s) ≤ 16 := by
    rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact log_totient hs
  rw [depth_eq,mul_assoc,mul_comm 16]
  exact mul_le_mul_of_nonneg_left hu h.ratio_pos.le

theorem Range.mix_ratio (h : Range n k) (hp : Pair P Q) :
    mix n k P Q ≤ 4 * depth n k P * rate Q := by
  rw [depth,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ h.log_pos]
  exact h.mix_est hp

theorem Range.mix_small (h : Range n k) (hp : Pair P Q) :
    mix n k P Q ≤ 4*ratioK n k := by
  have hu := h.depth_le hp.left
  exact (h.mix_ratio hp).trans
    ((mul_le_of_le_one_right (mul_nonneg (by norm_num) (h.depth_pos hp.left).le)
      (rate_short hp.right)).trans (mul_le_mul_of_nonneg_left hu (by norm_num)))

theorem Range.mixed_extent (h : Range n k) (hp : Pair P Q)
    (hu : level k ≤ mix n k P Q) : (Q:ℝ) ≤ 8*depth n k P := by
  have he := hu.trans (h.mix_ratio hp)
  have hc := (hu.trans_eq (mix_comm _ _ _ _)).trans (h.mix_control hp.swap)
  have hl : Real.log Q.minFac ≤ level k := Real.log_le_log
    (by exact_mod_cast Nat.minFac_pos Q) (by exact_mod_cast cutoff_base h.pos hp.right hc)
  have ht := Nat.totient_pos.mpr hp.right.pos
  rw [rate,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  have hφ : (Q.totient:ℝ) ≤ 4*depth n k P := by
    apply le_of_mul_le_mul_left _ (level_pos h.pos)
    linarith [mul_le_mul_of_nonneg_left hl (h.depth_pos hp.left).le]
  have ht' : (Q:ℝ) ≤ 2*Q.totient := by exact_mod_cast twice_totient hp.right
  linarith

theorem log_four (hk : 0 < k) : Real.log ((4*k:ℕ):ℝ) ≤ 2*level k := by
  have he : (((4*k:ℕ)):ℝ) ≤ (2*(k:ℝ))^2 := by
    exact_mod_cast (show 4*k ≤ (2*k)^2 by nlinarith)
  have hu := Real.log_le_log (by positivity) he
  rwa [Real.log_pow,Nat.cast_ofNat] at hu

theorem level_log (hk : 0 < k) : level k = Real.log 2 + Real.log k :=
  Real.log_mul (by norm_num) (by positivity)

theorem Range.b_phi (h : Range n k) (hs : IsPrimePow s) :
    (b n k s:ℝ)*s.totient ≤ 2 * ratioK n k * Real.log s.minFac := by
  have ht := Nat.totient_pos.mpr hs.pos
  have he := h.b_depth hs
  rwa [depth_eq,rate,← mul_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)] at he

theorem depth_phi (n k : ℕ) (hs : IsPrimePow s) :
    depth n k s * s.totient = ratioK n k * Real.log s.minFac := by
  have ht := Nat.totient_pos.mpr hs.pos
  rw [depth_eq,rate,mul_assoc,div_mul_cancel₀ _ (by positivity)]

end
end XII
