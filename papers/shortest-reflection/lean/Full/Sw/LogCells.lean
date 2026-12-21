import Sw.LogSeries

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

def scale : ℕ := 10^18
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

def charge (a b k : ℕ) := (scale*2*a^(2*k+1))/((2*k+1)*b^(2*k+1))
def subtotal (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => subtotal a b k + charge a b k

theorem single (p : 0 < b) (a i : ℕ) :
    (charge a b i:ℝ) ≤ scale*term ((a:ℝ)/b) i ∧
    (scale:ℝ)*term ((a:ℝ)/b) i ≤ (charge a b i:ℝ)+1 := by
  let c := scale*2*a^(2*i+1)
  let d := (2*i+1)*b^(2*i+1)
  have pd : 0 < d := by unfold d; positivity
  have e : (scale:ℝ)*term ((a:ℝ)/b) i = (c:ℝ)/d := by
    unfold c d term
    push_cast
    rw [div_pow,div_mul_eq_div_div]
    ring
  rw [e,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  have l : charge a b i * d ≤ c := Nat.div_mul_le_self c d
  have u : c < (charge a b i + 1) * d :=
    (Nat.div_lt_iff_lt_mul pd).mp (Nat.lt_succ_self _)
  exact ⟨by exact_mod_cast l,by exact_mod_cast u.le⟩

theorem bracket (p : 0 < b) (a k : ℕ) :
    (subtotal a b k:ℝ) ≤ scale*(∑ i ∈ range k,term ((a:ℝ)/b) i) ∧
    (scale:ℝ)*(∑ i ∈ range k,term ((a:ℝ)/b) i) ≤ (subtotal a b k:ℝ)+k := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih =>
    rw [subtotal,sum_range_succ,mul_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [ih.1,ih.2,(single p a k).1,(single p a k).2]

theorem tail_charge (p : 0 ≤ z) (u : z ≤ 1/3) : (scale:ℝ)*tailLog z ≤ 16 := by
  have b := pow_le_pow_left₀ p u 2
  have c := pow_le_pow_left₀ p u 33
  have d : 0 < 1-z^2 := by linarith
  rw [tailLog,←mul_div_assoc,div_le_iff₀ (by positivity)]
  norm_num [scale]
  linarith

end LogTest

end
end Shortest.Frequency
