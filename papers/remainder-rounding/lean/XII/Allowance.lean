import XII.Energy

/-! Polynomial numerator for δ and absorption of the exact-order cost (13), including bounded k. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k : ℕ} {A : ℝ}

def allowancePower (A : ℝ) := 33 + 24*13 + pricePower A*2 + 26*3

def numerator (A : ℝ) (n k : ℕ) := (2*(k:ℝ))^allowancePower A * (Real.log n)^3

theorem Range.half_lower (h : Range n k) : 4/(n:ℝ) ≤ halfSlack n k := by
  have hd : (1:ℝ) ≤ lengthD n k := by
    exact_mod_cast (show 1 ≤ lengthD n k by have := h.fits.two; omega)
  have he := energy_lower h.rank_pos h.npos
  have ha := F167.one_amp (raised n k) n (lengthD n k)
  rw [halfSlack,F167.delta]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx : (1:ℝ) ≤ (lengthD n k:ℝ)^13 := one_le_pow₀ hd
  have hy : (1:ℝ) ≤ F167.amplitude (raised n k) n (lengthD n k)^2 := one_le_pow₀ ha
  have hz : (1:ℝ) ≤ F167.energy (F167.rankB (raised n k)) n ^3 := one_le_pow₀ he
  calc _
      ≤ (2:ℝ)^32 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr

theorem Mild.margin_bound (h : Mild n k A) : slack n k ≤ numerator A n k / n := by
  let m := raised n k
  let D := lengthD n k
  have hh : (D:ℝ) ≤ (2*(k:ℝ))^24 := by exact_mod_cast h.D_le
  have he := h.E_bound
  have ha := h.amp_le
  have hl := F167.one_amp m n D
  have hv := energy_lower h.rank_pos h.npos
  have h2 : (2:ℝ) ≤ 2*k := by exact_mod_cast (show 2 ≤ 2*k by have := h.pos; omega)
  rw [slack,halfSlack,F167.delta,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hE : 0 ≤ F167.energy (F167.rankB m) n := zero_le_one.trans hv
  have hA : 0 ≤ F167.amplitude m n D := zero_le_one.trans hl
  have hu : (2:ℝ)^33 ≤ (2*(k:ℝ))^33 := pow_le_pow_left₀ (by norm_num) h2 _
  change 2 * (2^32 * (D:ℝ)^13 * F167.amplitude m n D ^ 2 *
    F167.energy (F167.rankB m) n ^ 3) ≤ _
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_succ']
  calc _
      ≤ (2*(k:ℝ))^33 * ((2*(k:ℝ))^24)^13 * ((2*(k:ℝ))^pricePower A)^2 *
        ((2*(k:ℝ))^26 * Real.log n)^3 := by
          have := h.log_pos
          gcongr
    _ = _ := by
      rw [numerator,allowancePower,pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,mul_pow]
      ring

theorem Range.jump_log (h : Range n k) :
    Real.log n ≤ 2*Real.log 2 + level k + Real.log (jump n k) := by
  have hk := h.pos
  have hj := h.jump_pos
  have he : n ≤ 8*k*jump n k := by
    have hu := Nat.lt_mul_div_succ n (by positivity : 0 < 4*k)
    change n < 4*k*(jump n k+1) at hu
    nlinarith
  have hh := Real.log_le_log (by exact_mod_cast h.npos : (0:ℝ)<n)
    (by exact_mod_cast he : (n:ℝ) ≤ 8*k*jump n k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    show (8:ℝ)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat] at hh
  rw [level_log hk]
  linarith

theorem Mild.step_gain (h : Mild n k A) :
    4*(XII.gain n k:ℝ)*2^k ≤ (jump n k:ℝ)^k := by
  have hk := h.pos
  have hg := gain_pos n k
  have hj := h.jump_pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
    show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_ofNat]
  have ht : 8*A + 32*level k^2 + 3*Real.log 2 ≤ Real.log (jump n k) := by
    linarith [h.jump_log,h.loose,Real.log_two_lt_d9]
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  linarith [h.gain,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right h1 (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

theorem Mild.step (h : Mild n k A) :
    4*(XII.gain n k:ℝ)*2^k/(window n*(jump n k:ℝ)^k) ≤ halfSlack n k := by
  have hw := window_pos h.npos
  have hj := h.jump_pos
  have hn := h.npos
  have hh : (n:ℝ) ≤ 4*window n := by exact_mod_cast (window_spec n).1
  refine le_trans ?_ h.half_lower
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_comm (4*(window n:ℝ))]
  exact mul_le_mul h.step_gain hh (by positivity) (by positivity)

end
end XII
