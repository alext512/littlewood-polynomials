import XII.ChainUp
import XII.Modulus

/-! The identity row is exactly log g and costs O(k + (k/h) ℓ²). -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section
open scoped ArithmeticFunction

variable {n k t D : ℕ} {A : ℝ}

theorem bill_one (m : ℕ → ℕ) (D : ℕ) : bill m D 1 = ∑ t ∈ Icc 1 D, Λ t * (m t:ℝ) := by
  simp only [bill,fee,sum_add_distrib]
  rw [show ∑ t ∈ Icc 1 D, lowerFee m 1 t = 0 from low_one m D,zero_add]
  simp only [upperFee,downCost,one_dvd,if_true,Nat.div_one]

theorem Range.log_gain (h : Range n k) :
    Real.log (gain n k) = bill (raised n k) (4*k) 1 := by
  rw [bill_one,gain,Nat.cast_prod,Real.log_prod]
  · rw [← add_sum_erase _ _ h.one_mem]
    simp only [show Λ 1 = 0 from ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (fun hp => hp.ne_one rfl),zero_mul,zero_add]
    refine sum_congr rfl fun d hd => ?_
    have he := (mem_erase.mp hd).1
    rw [raised_of_ne he,ArithmeticFunction.vonMangoldt_apply]
    split <;> simp [Real.log_pow,mul_comm]
  intro d _
  have hx := Nat.minFac_pos d
  split <;> positivity

theorem Range.lambda_charge (h : Range n k) (ht : t ∈ Icc 1 (4*k)) :
    Λ t * (raised n k t:ℝ) ≤ 2*Λ t +
      (8*ratioK n k*level k) * (Λ t * (t:ℝ)⁻¹) := by
  by_cases hp : IsPrimePow t
  · have hl := (log_minFac_le hp.pos).trans
      ((Real.log_le_log (by exact_mod_cast hp.pos)
        (by exact_mod_cast (mem_Icc.mp ht).2 : (t:ℝ) ≤ ((4*k:ℕ):ℝ))).trans (log_four h.pos))
    have hg : (b n k t:ℝ) ≤ 8*ratioK n k*level k*(t:ℝ)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast hp.pos)]
      have hh : (t:ℝ) ≤ 2*t.totient := by exact_mod_cast twice_totient hp
      linarith [h.b_phi hp,mul_le_mul_of_nonneg_left hl h.ratio_pos.le,
        mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (b n k t))]
    have hv : (raised n k t:ℝ) ≤ b n k t + (2:ℝ) := by
      rw [raised_of_ne hp.ne_one]
      exact_mod_cast (h.free hp).2
    have hu := mul_le_mul_of_nonneg_left (hv.trans (add_le_add hg le_rfl))
      (show 0 ≤ Λ t from ArithmeticFunction.vonMangoldt_nonneg)
    linarith
  simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp]

theorem Range.identity_bound (h : Range n k) (ha : Cheb A) :
    bill (raised n k) (4*k) 1 ≤ 8*A*k + 32*ratioK n k*(level k)^2 := by
  rw [bill_one]
  refine (sum_le_sum (fun _ ht => h.lambda_charge ht)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hk := h.pos
  have hr := h.ratio_pos
  have hl := level_pos hk
  have he := ha.bound (4*k)
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have ht := (mangoldt_over (by omega : 0 < 4*k)).trans
    (mul_le_mul_of_nonneg_left (log_four hk) (by norm_num))
  apply add_le_add
  · change 2*mass (Icc 1 (4*k)) ≤ _
    linarith
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8*ratioK n k*level k)).trans
    (le_of_eq (by ring))

theorem Range.gain_bound (h : Range n k) (ha : Cheb A) :
    Real.log (gain n k) ≤ 8*A*k + 32*ratioK n k*(level k)^2 :=
  h.log_gain.trans_le (h.identity_bound ha)

end
end XII
