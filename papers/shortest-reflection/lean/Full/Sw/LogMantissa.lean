import Sw.LogCells

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace LogTest
open Real

variable {a b d e j k l m n p q r s t u v : ℕ} {x y z : ℝ}

def Bound (x : ℝ) (a b : ℕ) : Prop :=
  (a:ℝ) ≤ scale*log x ∧ (scale:ℝ)*log x ≤ b

theorem Bound.narrow (h : Bound x a b) (p : l ≤ a) (q : b ≤ u) : Bound x l u :=
  ⟨le_trans (by exact_mod_cast p) h.1,le_trans h.2 (by exact_mod_cast q)⟩

theorem Bound.mul (p : 0 < x) (q : 0 < y)
    (h : Bound x a b) (g : Bound y l u) : Bound (x*y) (a+l) (b+u) := by
  unfold Bound
  rw [Real.log_mul p.ne' q.ne',mul_add,Nat.cast_add,Nat.cast_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩

theorem Bound.pow (h : Bound x a b) (k : ℕ) : Bound (x^k) (k*a) (k*b) := by
  unfold Bound
  rw [Real.log_pow,mul_left_comm,Nat.cast_mul,Nat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

theorem mantissa (p : 0 < b) (l : b ≤ a) (u : a ≤ 2*b) :
    Bound ((a:ℝ)/b) (subtotal (a-b) (a+b) 16) (subtotal (a-b) (a+b) 16+32) := by
  let z : ℝ := ((a-b:ℕ):ℝ)/(a+b:ℕ)
  have f : 1 ≤ (a:ℝ)/b := (one_le_div (by positivity)).mpr (by exact_mod_cast l)
  have t : z = ((a:ℝ)/b-1)/((a:ℝ)/b+1) := by
    unfold z
    rw [Nat.cast_sub l,Nat.cast_add]
    field_simp
  have v := paper_13 f t
  have lt : 0 ≤ z := by unfold z; positivity
  have ht : z ≤ 1/3 := by
    unfold z
    rw [Nat.cast_sub l,Nat.cast_add,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [(show (a:ℝ) ≤ 2*b by exact_mod_cast u)]
  have g : (subtotal (a-b) (a+b) 16:ℝ) ≤ scale*partialLog z ∧
      (scale:ℝ)*partialLog z ≤ (subtotal (a-b) (a+b) 16:ℝ)+16 := by
    simpa only [partialLog,z,Nat.cast_ofNat] using bracket (b:=a+b) (by positivity) (a-b) 16
  have m := mul_le_mul_of_nonneg_left v.2 scale_pos.le
  refine ⟨g.1.trans (mul_le_mul_of_nonneg_left v.1 scale_pos.le),?_⟩
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [m,g.2,tail_charge lt ht]

def baseTwo := subtotal 1 3 16
theorem two : Bound 2 baseTwo (baseTwo+32) := by
  convert mantissa (a:=2) (b:=1) (by decide) (by decide) (by decide) using 1
  norm_num

def low (d j : ℕ) := subtotal (d-2^j) (d+2^j) 16 + j*baseTwo
def high (d j : ℕ) := subtotal (d-2^j) (d+2^j) 16 + 32 + j*(baseTwo+32)

theorem integer (l : 2^j ≤ d) (u : d ≤ 2*2^j) : Bound d (low d j) (high d j) := by
  have m := mantissa (by positivity) l u
  have p := lt_of_lt_of_le (by positivity) l
  rw [Nat.cast_pow,Nat.cast_ofNat] at m
  have g := Bound.mul (by positivity) (by positivity) m (two.pow j)
  rwa [div_mul_cancel₀ _ (by positivity)] at g

end LogTest

end
end Shortest.Frequency
