import Arithmetic.MissingScalar

/-! The ceiling scalar is within the uniform price in the large prime estimate. -/
namespace Arithmetic
noncomputable section

theorem missing_fee {p : ℕ} (hp : p.Prime) (k : ℕ) :
    2*(missingScalar k p:ℝ)*p ≤ fee k p := by
  rw [fee]
  have hφ : (0:ℝ) < ↑(p-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hu : ⌈(k:ℝ)/(p-1:ℕ)⌉₊ ≤ k/p.totient+1 := by
    rw [Nat.ceil_le,div_le_iff₀ hφ,Nat.totient_prime hp]
    have hlt : k < (k/(p-1)+1)*(p-1) := by
      rw [add_mul,one_mul,mul_comm (k/(p-1))]
      have := Nat.mod_add_div k (p-1)
      have := Nat.mod_lt k (Nat.sub_pos_of_lt hp.one_lt)
      omega
    exact_mod_cast hlt.le
  have hp' : missingScalar k p ≤ p^(k/p.totient+1) := Nat.pow_le_pow_right hp.pos hu
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (by exact_mod_cast hp')
    (by positivity) (by norm_num)) (by positivity)

end
end Arithmetic
