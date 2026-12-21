import Sw.SpanMode

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {u v w : Biased.Bias n}
  {x y g : Fin n → ℤ} {V : Biased.Table n d} {a : Biased.Mode d L}
  {z : Seq ℝ} {A : ℤ[X]} {bad : Finset ℕ}

def joint (n k q : ℕ) : Biased.Table n (k+q) :=
  fun i j => if j.val < k then (i.val:ℤ)^j.val else if i.val%q=j.val-k then 1 else 0

theorem joint_columns (n k q : ℕ) : Columns k q (joint n k q) := by
  intro j
  by_cases h : j.val < k
  · simp only [joint,if_pos h,Int.cast_pow,Int.cast_natCast]
    exact InSpan.plain (f:=fun i => (i:ℝ)^j.val) (power_order h)
  simp only [joint,if_neg h,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
  apply InSpan.periodic (c:=fun i => if i%q=j.val-k then 1 else 0)
  intro i
  simp only [Nat.add_mod_right]

def Costs (V : Biased.Table n d) (k : ℕ) :=
  ∀ i j, |V i j| ≤ (n:ℤ)^k

theorem joint_cost (pn : 2 ≤ n) (k q : ℕ) : Costs (joint n k q) k := by
  intro i j
  have pos : 0 < n := by omega
  have g : (1:ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [joint]
  split
  next h =>
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.pow_le_pow_left i.isLt.le j.val).trans (Nat.pow_le_pow_right pos h.le)
  split
  · rw [abs_one]; exact one_le_pow₀ g
  rw [abs_zero]; positivity

theorem cost_sum (c : Costs V k) (pn : 2 ≤ n) (t : Fin d) :
    4*∑ i, |V i t| < ((n^(k+4):ℕ):ℤ) := by
  have h := sum_le_sum (s:=univ) (fun i _ => c i t)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←pow_succ'] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 4))
  have p : 0 < n := by omega
  have q : 4 < n^3 := lt_of_lt_of_le (by decide : 4 < (2:ℕ)^3) (Nat.pow_le_pow_left pn _)
  rw [show k+4=3+(k+1) by omega,pow_add n 3]
  exact_mod_cast Nat.mul_lt_mul_of_pos_right q (pow_pos p (k+1))

theorem Survey.total_cost (t : Survey s k n G) (q : ℕ) (size : q ≤ 2^25) :
    (↑(k+q:ℕ):ℝ)*Real.log ((n^(k+4):ℕ):ℝ) ≤ gross n := by
  have := t.degree
  exact cost_test (by omega) (by omega) n

theorem Survey.joint (t : Survey s k n G) (size : s.Q ≤ 2^25)
    (p : Aligned s k n z A) (w : Available n z bad) (o : Parity n A) :
    ∃ y, Reached (Shortest.Frequency.joint n k s.Q) (traceAt z n) (valuesOf A n) y := by
  have h := t.first
  refine (joint_columns _ _ _).deliver t p w o (by omega)
    (L:=n^(k+4)) (t.length_two.trans (Nat.le_self_pow (by omega) n)) ?_
    (t.total_cost _ size)
  intro i
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (2:ℤ) ≤ 4)
    (sum_nonneg (fun _ _ => abs_nonneg _))) (cost_sum (joint_cost t.length_two k _) t.length_two i)

end
end Shortest.Frequency
