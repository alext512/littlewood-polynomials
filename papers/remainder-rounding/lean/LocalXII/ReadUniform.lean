import LocalXII.ReadAdvice

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Resources
open SignReserve Schedule Compression Spec Cost
open scoped Classical
variable {ι : Type} {N a b c d n k w u v r J D q : ι → ℕ}
open Direct Backend Circuit
variable {n d k D w r s b t u v a q i : ℕ} {e : Entry} {l : Book} {x y : Data} {mode : Option ℤ}
    {L G T P : ℤ[X]} {A δ : ℝ} {oracle : ℕ → Vec G} {m : ℕ → ℕ} {U : ℕ → ℤ} {W : ℕ → ℝ}
open Filter

def uniformSize (n k : ℕ) := leastRank k ^ leastRank k + digits n + 2

theorem van_pos (hk : 0 < k) : 0 ≤ vanCost k :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 2*k by omega)))

theorem uniform_bits (hk : 0 < k) (n c : ℕ) :
    (uniformSize n k:ℝ)^c ≤ Real.exp (16*c*vanCost k) * ((digits n:ℝ)+3)^c := by
  let R := Real.exp (16*vanCost k)
  have f : ((leastRank k:ℝ)^leastRank k) ≤ R :=
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans (rank_size hk)
  have g : 1 ≤ R := Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (van_pos hk))
  have b : (uniformSize n k:ℝ) ≤ R*((digits n:ℝ)+3) := by
    unfold uniformSize
    push_cast
    linarith [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℝ) (digits n))]
  apply (pow_le_pow_left₀ (by positivity) b c).trans_eq
  rw [mul_pow,← Real.exp_nat_mul,show (c:ℝ)*(16*vanCost k)=16*c*vanCost k by ring]

set_option exponentiation.threshold 5000 in
theorem uniform_cost {c : ℕ} (p : Universal c) (hk : 0 < k) (cond : k < Spec.T n)
    (sg : RightSign mode k) (long : (2*k:ℝ)^4716*B n k ≤ n)
    (cost : Real.exp (1600*vanCost k) ≤ n) :
    PairLedger n k mode (alternating (leastRank k)) (uniformSize n k^c) := by
  obtain ⟨h,le⟩ := uniform_input k
  refine PairLedger.mono (pair_scaled p hk cond h sg (inflate (a:=2100) hk long) ?_)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right le _) _) _)
  have enough := pow_le_pow_left₀ (by positivity) (rank_size hk) 100
  rw [← Real.exp_nat_mul,show ((100:ℕ):ℝ)*(16*vanCost k) = 1600*vanCost k by ring] at enough
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) 100).trans (by
    exact_mod_cast enough.trans cost)

theorem log_digits :
    ∀ᶠ n : ℕ in atTop, (digits n:ℝ)+3 ≤ (Real.log n)^2 := by
  have large := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large.eventually (eventually_ge_atTop (6:ℝ)),eventually_gt_atTop 0]
    with n hi hn
  change (6:ℝ) ≤ Real.log n at hi
  have f := natural_log_cost (by omega : 0 < 2*n)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at f
  have t : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold digits
  push_cast
  nlinarith

end Resources

end
end LocalXII
