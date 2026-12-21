import Sw.LogRates
import Sw.Edge

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

theorem price_as (h : Nat.Prime p) (e : ℕ) (x : ℝ) :
    price x e p = x * log p / (p^(e+1)).totient := by
  rw [Nat.totient_prime_pow h (by omega),Nat.add_sub_cancel,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h.one_lt.le,Nat.cast_one]
  rfl

theorem floor (p i k d j : ℕ) (pos : 2 ≤ p) (h : 2^j ≤ p ∧ p ≤ 2*2^j ∧
    scale*d*(p^i*(p-1)) < k*low p j) : (d:ℝ) < price k i p := by
  have g : (scale:ℝ)*d*((p:ℝ)^i*(p-1)) < k*(low p j : ℝ) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ p by omega)]
    exact_mod_cast h.2.2
  have px : (1:ℝ) < p := by exact_mod_cast pos
  unfold price
  rw [lt_div_iff₀ (mul_pos (pow_pos (zero_lt_one.trans px) i) (sub_pos.mpr px))]
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith only [g,mul_le_mul_of_nonneg_left (integer h.1 h.2.1).1
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem ceil (p i k d j : ℕ) (pos : 2 ≤ p) (h : 2^j ≤ p ∧ p ≤ 2*2^j ∧
    k*high p j < scale*d*(p^i*(p-1))) : price k i p < (d:ℝ) := by
  have g : (k:ℝ)*high p j < (scale:ℝ)*d*((p:ℝ)^i*(p-1)) := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ p by omega)]
    exact_mod_cast h.2.2
  have px : (1:ℝ) < p := by exact_mod_cast pos
  unfold price
  rw [div_lt_iff₀ (mul_pos (pow_pos (zero_lt_one.trans px) i) (sub_pos.mpr px))]
  apply lt_of_mul_lt_mul_left _ scale_pos.le
  linarith only [g,mul_le_mul_of_nonneg_left (integer h.1 h.2.1).2
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem internal (q i k d j : ℕ) (pos : 3 ≤ p) (hp : p ≤ q) (h : 2^j ≤ q ∧
    q ≤ 2*2^j ∧ scale*d*(q^i*(q-1)) < k*low q j) :
    (d:ℝ) < price k i p :=
  (floor q i k d j (by omega) h).trans_le (compare k pos hp le_rfl)

theorem external (q i k d j : ℕ) (pos : 3 ≤ q) (hp : q ≤ p) (ei : i ≤ e)
    (h : 2^j ≤ q ∧ q ≤ 2*2^j ∧ k*high q j < scale*d*(q^i*(q-1))) :
    price k e p < (d:ℝ) :=
  (compare k pos hp ei).trans_lt (ceil q i k d j (by omega) h)

end LogTest

end
end Shortest.Frequency
