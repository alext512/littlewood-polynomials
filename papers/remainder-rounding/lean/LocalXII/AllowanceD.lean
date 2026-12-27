import LocalXII.PrimaryCost
import LocalXII.AdviceSize
import LocalXII.Absolute

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Inner
open XII SignReserve Filter
open scoped Classical
variable {n k d s : ℕ} {A δ : ℝ} {H : ℤ[X]} {W : ℝ[X]} {L G : ℤ[X]}

set_option exponentiation.threshold 5000

def degree (A : ℝ) := 1891 + pricePower A

def paid (A : ℝ) (n k : ℕ) := (2*k)^degree A * Spec.digits n

def allowance (A : ℝ) (n k : ℕ) := (paid A n k:ℝ) / n

theorem paid_pos (A : ℝ) (n : ℕ) (hk : 0 < k) : 1 ≤ paid A n k :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Spec.digits_pos n)

theorem allowance_pos (A : ℝ) (hn : 0 < n) (hk : 0 < k) : 0 < allowance A n k :=
  div_pos (by exact_mod_cast paid_pos A n hk) (by positivity)

theorem allowance_one (hn : 0 < n) (room : paid A n k ≤ n) : allowance A n k ≤ 1 :=
  (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast room)

theorem digit_bound (hn : 0 < n) : Real.log (2 * (n:ℝ)) ≤ Spec.digits n := by
  have h : 2*n ≤ 2^Spec.digits n := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have le := Real.log_le_log (by positivity : 0 < (2:ℝ)*n)
    (by exact_mod_cast h : (2:ℝ)*n ≤ (2:ℝ)^Spec.digits n)
  rw [Real.log_pow] at le
  exact le.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem log_guard (A : ℝ) (hn : 0 < n) (hk : 0 < k) :
    logSlack (allowance A n k) ≤ Spec.digits n := by
  have h : (1:ℝ) ≤ paid A n k := by exact_mod_cast paid_pos A n hk
  have pos := allowance_pos A hn hk
  refine (Real.log_le_log (by positivity : (0:ℝ) < 2 / allowance A n k) ?_).trans
    (digit_bound hn)
  rw [allowance,div_div_eq_mul_div]
  exact div_le_self (by positivity) h

theorem poly_bound (hk : 0 < k) : P₀ (length k) ≤ (2*k:ℝ)^1890 := by
  have h : 2 ≤ 2*(k:ℝ) := by exact_mod_cast (show 2 ≤ 2*k by omega)
  rw [P₀,length,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,show 1890=21*90 by decide,
    pow_mul,show 21=20+1 by decide,pow_succ' (2*k:ℝ) 20]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem paid_size (h : Mild n k A) :
    P₀ (length k) * (amplitude (XII.copies n k) n (length k) + logSlack (allowance A n k))
      ≤ n * allowance A n k := by
  have hn := h.npos
  have hk := h.pos
  have hl : (1:ℝ) ≤ (2*k:ℝ)^pricePower A :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2*k by omega))
  have hd : (1:ℝ) ≤ Spec.digits n := by exact_mod_cast Spec.digits_pos n
  have sum : amplitude (XII.copies n k) n (length k) + logSlack (allowance A n k)
      ≤ (2*k)*(2*k:ℝ)^pricePower A * Spec.digits n := by
    have t : (2:ℝ) ≤ 2*k := by exact_mod_cast (show 2 ≤ 2*k by omega)
    have h₁ := (price_control h).trans (le_mul_of_one_le_right (by positivity) hd)
    have h₂ := (log_guard A hn hk).trans (le_mul_of_one_le_left (by positivity) hl)
    rw [mul_assoc]
    exact (add_le_add h₁ h₂).trans (by rw [← two_mul]; gcongr)
  refine (mul_le_mul_of_nonneg_left sum (show 0 ≤ P₀ (length k) by unfold P₀; positivity)).trans ?_
  rw [allowance,mul_div_cancel₀ _ (by positivity),paid,degree,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_ofNat,pow_add,show 1891=1890+1 by decide,pow_succ]
  refine (mul_le_mul_of_nonneg_right (poly_bound hk) (by positivity :
    0 ≤ (2*k)*(2*k:ℝ)^pricePower A * Spec.digits n)).trans ?_
  simp only [mul_assoc,le_refl]

end Inner

end
end LocalXII
