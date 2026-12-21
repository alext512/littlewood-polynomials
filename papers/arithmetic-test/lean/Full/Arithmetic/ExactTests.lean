import Arithmetic.Representatives

/-! Exact arithmetic comparison rules. The two different endpoint
conventions in (3) and (4) are kept separate. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m k u v d j : ℕ} {a : ℝ}

theorem height_le_iff (m n : ℕ) : height m ≤ n ↔ ell m ≤ n^4 := by
  rw [height,Nat.ceil_le,← pow_le_pow_iff_left₀
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      (by decide : (4:ℕ) ≠ 0)]
  have he : (1:ℝ)/4 = (↑(4:ℕ):ℝ)⁻¹ := by norm_num
  rw [he,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)]
  exact_mod_cast Iff.rfl

theorem cap_le_iff (hm : 2 ≤ m) (n : ℕ) : cap m ≤ n ↔ 2*m^2 ≤ n*ell m := by
  rw [cap,Nat.ceil_le,div_le_iff₀ (by exact_mod_cast ell_pos hm)]
  norm_cast

theorem retained_rational (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) :
    d ∈ retained m k ((u:ℝ)/v) ↔
      IsPrimePow d ∧ (block m)^(u*d.totient) ≤ d.minFac^(k*v) := by
  rw [mem_retained hm (by positivity)]
  apply and_congr_right
  intro hd
  have hp := Nat.minFac_pos d
  have ht := Nat.totient_pos.mpr hd.pos
  have hx := block_pos m
  have he : (block m)^(u*d.totient) ≤ d.minFac^(k*v) ↔
      Real.log ((block m:ℝ)^(u*d.totient)) ≤ Real.log ((d.minFac:ℝ)^(k*v)) := by
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast
  rw [he,Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_mul,score,scale,
    div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  ring_nf

theorem full_integer (hm : 2 ≤ m) :
    d ∈ retained m k (eps m) ↔
      IsPrimePow d ∧ (block m)^d.totient ≤ d.minFac^(k*(16*height m)) := by
  have hh := height_pos hm
  simpa only [one_mul,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,eps] using
    (retained_rational (d := d) (k := k) (by omega : 0 < m)
      (by decide : 0 < 1) (by positivity : 0 < 16*height m))

theorem score_power (hd : IsPrimePow d) (k : ℕ) :
    Real.exp (score k d) ^ d.totient = (d.minFac:ℝ)^k := by
  have hφ : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd.pos
  rw [← Real.exp_nat_mul,score,mul_div_cancel₀ _ hφ.ne',Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Nat.minFac_pos _)]

theorem orders_integer (hd : IsPrimePow d) :
    j ∈ orders m k d ↔ j ≤ k ∧
      (2*block m)^(j*d.totient) < d.minFac^k * j.factorial^d.totient := by
  have hφ := Nat.totient_pos.mpr hd.pos
  have hj := Nat.factorial_pos j
  rw [mem_orders,← pow_lt_pow_iff_left₀ (cost_pos m j).le (Real.exp_pos _).le hφ.ne',
    score_power hd,cost,div_pow,← pow_mul,div_lt_iff₀ (by positivity)]
  norm_cast

theorem mult_integer (hd : IsPrimePow d) (m k : ℕ) :
    mult m k d = ((range (k+1)).filter fun j =>
      (2*block m)^(j*d.totient) < d.minFac^k * j.factorial^d.totient).sup id := by
  unfold mult
  congr 1
  ext j
  simp only [orders_integer hd,mem_filter,mem_range,Nat.lt_succ_iff]

def epsQ (m : ℕ) : ℚ := 1 / (16 * (height m:ℚ))
def marginQ (m : ℕ) (u : ℚ) : ℚ := (2:ℚ)^⌈(m:ℚ)*(-1+u+epsQ m)⌉

theorem epsQ_cast (m : ℕ) : (epsQ m:ℝ) = eps m := by
  simp [epsQ,eps]

theorem ceil_rat (a : ℚ) : ⌈(a:ℝ)⌉ = ⌈a⌉ := by
  apply le_antisymm
  · rw [Int.ceil_le]
    exact_mod_cast Int.le_ceil a
  · rw [Int.ceil_le]
    exact_mod_cast Int.le_ceil (a:ℝ)

theorem marginQ_cast (m : ℕ) (u : ℚ) : (marginQ m u:ℝ) = margin m (u:ℝ) := by
  rw [marginQ,Rat.cast_zpow,← ceil_rat]
  simp [margin,epsQ_cast]

theorem margin_le_one (hm : 2 ≤ m) (ha : Allowed m a) : margin m a ≤ 1 := by
  apply zpow_le_one_of_nonpos₀ (by norm_num)
  rw [Int.ceil_le,Int.cast_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [eps_le hm,ha.2])

theorem inner_range (hm : 2 ≤ m) (ha : Allowed m a) : 1-margin m a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (margin_le_one hm ha),sub_le_self _ (margin_pos _ _).le⟩

end
end Arithmetic
