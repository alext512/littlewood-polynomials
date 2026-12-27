import LocalXII.Rate

namespace LocalXII
open Polynomial Finset SignReserve
noncomputable section

/-- Frequency step from (8), using the positive ceiling at positive order. -/
def stride (n j : ℕ) := if j = 0 then 1 else (n+3*j-1)/(3*j)

variable {j n D : ℕ}

theorem stride_bracket (hn : 0 < n) (hj : 0 < j) :
    n ≤ 3*j*stride n j ∧ 3*j*stride n j < n+3*j := by
  let a := 3*j
  have pos : 0 < a := by unfold a; omega
  have eq := Nat.mod_add_div (n+a-1) a
  have sm := Nat.mod_lt (n+a-1) pos
  rw [stride,if_neg hj.ne']
  change n ≤ a*((n+a-1)/a) ∧ a*((n+a-1)/a) < n+a
  omega

theorem stride_pos (hn : 0 < n) (j : ℕ) : 0 < stride n j := by
  by_cases hj : j=0
  · simp [hj,stride]
  have lt := hn.trans_le (stride_bracket hn (Nat.pos_of_ne_zero hj)).1
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,mul_zero] at lt
  omega

theorem stride_loss (hn : 0 < n) (j : ℕ) : (2/(stride n j:ℝ))^j ≤ rate n j := by
  by_cases h : j=0
  · simp [h,rate]
  have hi := Nat.pos_of_ne_zero h
  have le : (n:ℝ) ≤ 3*j*(stride n j:ℝ) := by exact_mod_cast (stride_bracket hn hi).1
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by exact_mod_cast stride_pos hn j) (by exact_mod_cast hn),
    max_eq_right (by exact_mod_cast hi : (1:ℝ) ≤ j)]
  linarith

theorem long_enough (hD : 1 ≤ D) (long : 100*D^7 ≤ n) : 100*D ≤ n ∧ 100*D^3 ≤ n := by
  exact ⟨le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 7 ≠ 0) D)) long,
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hD (by decide : 3 ≤ 7))).trans long⟩

theorem fits_wave (hD : 1 ≤ D) (long : 100*D^7 ≤ n) (small : j ≤ D) :
    j * stride n j + D^3 + n/2 < n := by
  obtain ⟨l,r⟩ := long_enough hD long
  by_cases z : j=0
  · subst j; rw [zero_mul]; omega
  have hi := (stride_bracket (by omega : 0 < n) (Nat.pos_of_ne_zero z)).2
  rw [mul_assoc] at hi
  omega

theorem half_bound (hn : 2 ≤ n) {B : ℝ} (pos : 0 ≤ B) :
    B/((n/2:ℕ):ℝ) ≤ 3*B/n := by
  have le : (n:ℝ) ≤ 3*((n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
  rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < n/2 by omega))
    (by exact_mod_cast (show 0 < n by omega))]
  linarith [mul_le_mul_of_nonneg_left le pos]

end
end LocalXII
