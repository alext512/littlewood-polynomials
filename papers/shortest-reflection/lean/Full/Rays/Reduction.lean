import Rays.Cycle
import Rays.Binomial
import Mathlib.Data.Nat.Choose.Sum

/-! A reduction of an arbitrary polynomial multiple on the actual cycle.
No assumption on the degree or coefficients of the cofactor is needed. -/
namespace Rays
open Polynomial Finset

theorem expanded (q i : ℕ) (g : ℤ[X]) :
    slot q i g =
      ∑ a ∈ range (q+1), (q.choose a : ℤ) * slot q i (g * (X-1)^a) := by
  calc
    _ = slot q i (g * ((X-1)+1)^q) := by rw [sub_add_cancel, wrap]
    _ = _ := by
      rw [add_pow, mul_sum, map_sum]
      apply sum_congr rfl
      intro a _
      rw [one_pow, mul_one, ← mul_assoc, mul_comm _ (↑(q.choose a) : ℤ[X]),
        ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem reduce_top {q : ℕ} (hq : 0 < q) (i : ℕ) (g : ℤ[X]) :
    slot q i (g * (X-1)^q) =
      -(∑ a ∈ Ico 1 q, (q.choose a : ℤ) * slot q i (g * (X-1)^a)) := by
  have he := expanded q i g
  rw [sum_range_succ, ← sum_range_add_sum_Ico _ (show 1 ≤ q from hq)] at he
  simp only [sum_range_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    pow_zero, mul_one] at he
  omega

theorem jump_size {p m : ℕ} (hp : Nat.Prime p) :
    m + (p-1)*m = p*m ∧ m ≤ (p-1)*m := by
  have h := hp.two_le
  constructor
  · rw [← one_add_mul, show 1+(p-1) = p by omega]
  · exact Nat.le_mul_of_pos_left _ (by omega)

theorem jump {p m k j : ℕ} (hp : Nat.Prime p)
    (hk : m+(j+1)*((p-1)*m) ≤ k) :
    p*m ≤ k ∧ j*((p-1)*m) ≤ k-p*m := by
  have e := (jump_size (m:=m) hp).1
  rw [Nat.succ_mul] at hk
  omega

theorem shorter {p m k j : ℕ} (hp : Nat.Prime p) (h : j*((p-1)*m) ≤ k) :
    m+(j-1)*((p-1)*m) ≤ k ∨ j = 0 := by
  obtain _ | j := j
  · exact Or.inr rfl
  · left
    rw [Nat.succ_mul] at h
    rw [Nat.succ_sub_one]
    have := (jump_size (m:=m) hp).2
    omega

end Rays
