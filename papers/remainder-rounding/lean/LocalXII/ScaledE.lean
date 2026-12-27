import LocalXII.PaymentE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {n k D d : ℕ} {L : ℤ[X]} {mode : Option ℤ}

theorem scaled (hk : 0 < k) (cond : k < T n)
    (ord : Relation L (k+1)) (sg : RightSign mode k)
    (first : ((2*k:ℝ)^2100)*Z n k ≤ n) (second : (2*L.natDegree)^100 ≤ n) :
    ∃ f, Result n k mode f := by
  obtain ⟨cap,depth⟩ := large_first hk first
  let D := max (D₀ k) L.natDegree
  have two := D₀_two hk
  have a : D₀ k ≤ D := le_max_left _ _
  have j : L.natDegree ≤ D := le_max_right _ _
  have high : (2*D)^100 ≤ n := by
    unfold D
    rcases max_choice (D₀ k) L.natDegree with h|h
    · simpa only [h]
    · simpa only [h]
  obtain ⟨len,price⟩ := large_second (two.trans a) high
  have pos : 0 < D₀ k := (by decide : 0 < 2).trans_le two
  have hn : 0 < n := (pow_pos (Nat.mul_pos (by decide) pos) _).trans_le depth
  have long : 100*(D₀ k)^7 ≤ n := by
    rw [mul_pow] at depth
    exact (Nat.mul_le_mul (by decide : 100 ≤ 2^100)
      (Nat.pow_le_pow_right pos (by decide : 7 ≤ 100))).trans depth
  have z : 0 < Z n k := Real.exp_pos _
  have ft : 6*(D₀ k:ℝ)^42*Z n k ≤ n := le_trans (by gcongr; norm_num) cap
  refine finite_raw hn hk cond sg long (first_offer hk ft) ?_ ord j a len price
  rw [show 48*(D₀ k:ℝ)^9*(Z n k*(D₀ k:ℝ)^3) = 48*(D₀ k:ℝ)^12*Z n k by ring]
  have le : (D₀ k:ℝ)^12 ≤ (D₀ k:ℝ)^42 :=
    pow_le_pow_right₀ (by exact_mod_cast pos) (by decide)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (48:ℝ) ≤ 100)
    le (by positivity) (by norm_num)) z.le).trans cap

end Spec

end
end LocalXII
