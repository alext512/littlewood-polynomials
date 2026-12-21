import Arithmetic.Grid
import Mathlib.Algebra.BigOperators.Intervals

/-! Reflected shifts on a finite line, with reflection halfway between
the endpoint and the first missing site at either end. -/
namespace Arithmetic
open Finset
noncomputable section

def ahead (T i d : ℕ) := if i+d < T then i+d else 2*T-1-(i+d)
def behind (i d : ℕ) := if d ≤ i then i-d else d-1-i

def timeStep (T d : ℕ) (u : ℕ → ℝ) (i : ℕ) := u (ahead T i d) + u (behind i d)

variable {T i d B : ℕ} {u v : ℕ → ℝ} {a : ℝ}

theorem ahead_lt (hi : i < T) (hd : d ≤ T) : ahead T i d < T := by
  unfold ahead
  split <;> omega

theorem behind_lt (hi : i < T) (hd : d ≤ T) : behind i d < T := by
  unfold behind
  split <;> omega

theorem timeStep_bound (hu : ∀ i < T, |u i| ≤ a) (hi : i < T) (hd : d ≤ T) :
    |timeStep T d u i| ≤ 2*a := by
  rw [timeStep,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hu _ (ahead_lt hi hd)) (hu _ (behind_lt hi hd)))

theorem slide_adj (u v : ℕ → ℝ) (hd : d ≤ T) :
    (∑ i ∈ range T, u i * v (ahead T i d)) =
      (∑ i ∈ range (T-d), u i * v (d+i)) +
      ∑ i ∈ range d, u (T-d+i) * v (T-d+(d-1-i)) := by
  have he := sum_range_add (fun i => u i * v (ahead T i d)) (T-d) d
  rw [Nat.sub_add_cancel hd] at he
  rw [he]
  refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · have := mem_range.mp hi
    rw [ahead,if_pos (by omega),add_comm i d]
  · have := mem_range.mp hi
    rw [ahead,if_neg (by omega)]
    congr 2
    omega

theorem back_adj (u v : ℕ → ℝ) (hd : d ≤ T) :
    (∑ i ∈ range T, u i * v (behind i d)) =
      (∑ i ∈ range d, u i * v (d-1-i)) +
      ∑ i ∈ range (T-d), u (d+i) * v i := by
  have he := sum_range_add (fun i => u i * v (behind i d)) d (T-d)
  rw [Nat.add_sub_of_le hd] at he
  rw [he]
  refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · have := mem_range.mp hi
    rw [behind,if_neg (by omega)]
  · rw [behind,if_pos (by omega),Nat.add_sub_cancel_left]

theorem turn_sum (d : ℕ) (u v : ℕ → ℝ) :
    ∑ i ∈ range d, u i * v (d-1-i) = ∑ i ∈ range d, v i * u (d-1-i) := by
  rw [← sum_range_reflect (fun i => u i * v (d-1-i))]
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [show d-1-(d-1-i) = i by omega,mul_comm]

theorem timeStep_adj (u v : ℕ → ℝ) (hd : d ≤ T) :
    ∑ i ∈ range T, u i * timeStep T d v i = ∑ i ∈ range T, v i * timeStep T d u i := by
  simp only [timeStep,mul_add,sum_add_distrib,slide_adj _ _ hd,back_adj _ _ hd]
  rw [turn_sum d u v,turn_sum d (fun i => u (T-d+i)) (fun i => v (T-d+i))]
  have he (f g : ℕ → ℝ) :
      ∑ i ∈ range (T-d), f i * g (d+i) = ∑ i ∈ range (T-d), g (d+i) * f i :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he u v,he v u]
  ring

def blur (T B : ℕ) (u : ℕ → ℝ) (i : ℕ) :=
  (∑ d ∈ range B, timeStep T d u i) / (2*(B:ℝ))

theorem blur_adj (u v : ℕ → ℝ) (hb : B ≤ T) :
    ∑ i ∈ range T, u i * blur T B v i = ∑ i ∈ range T, v i * blur T B u i := by
  simp only [blur,← mul_div_assoc,← Finset.sum_div,mul_sum]
  rw [sum_comm,sum_comm (f := fun i d => v i * timeStep T d u i)]
  exact congrArg (· / (2*(B:ℝ))) (sum_congr rfl fun d hd =>
    timeStep_adj _ _ ((mem_range.mp hd).le.trans hb))

theorem blur_const (T : ℕ) (hb : 0 < B) (a : ℝ) (i : ℕ) :
    blur T B (fun _ => a) i = a := by
  simp only [blur,timeStep,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem blur_sum (u : ℕ → ℝ) (hb : 0 < B) (ht : B ≤ T) :
    ∑ i ∈ range T, blur T B u i = ∑ i ∈ range T, u i := by
  simpa only [one_mul,mul_one,blur_const _ hb] using blur_adj (fun _ => 1) u ht

theorem blur_bound (hu : ∀ i < T, |u i| ≤ a) (hi : i < T) (hb : 0 < B) (ht : B ≤ T) :
    |blur T B u i| ≤ a := by
  rw [blur,abs_div,abs_of_pos (by positivity : 0 < 2*(B:ℝ)),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2*a) ?_).trans ?_)
  · exact fun d hd => timeStep_bound hu hi ((mem_range.mp hd).le.trans ht)
  · rw [card_range,nsmul_eq_mul]
    exact le_of_eq (by ring)

end
end Arithmetic
