import Symmetry.Size

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The exact top difference on a progression rescales by a power
when its step is changed by a positive integer factor. -/

variable {a b k : ℕ} {R : Type} [CommRing R] {u : Seq R}

def Repeats (b : ℕ) (u : Seq R) : Prop := ∀ j, u (j+b) = u j
def block (d a : ℕ) : ℤ[X] := ∑ j ∈ range a, X^(j*d)

theorem repeats_iff : Repeats b u ↔ act (delta b) u = 0 := by
  constructor
  · intro h
    funext j
    rw [act_delta,h j,sub_self,Pi.zero_apply]
  · intro h j
    exact sub_eq_zero.mp ((act_delta b u j).symm.trans (congrFun h j))

omit [CommRing R] in
theorem Repeats.mult (h : Repeats b u) (j r : ℕ) : u (j+r*b) = u j := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.succ_mul,← Nat.add_assoc,h,ih]

omit [CommRing R] in
theorem Repeats.remainder (h : Repeats b u) (j : ℕ) : u j = u (j%b) := by
  simpa only [Nat.mul_comm (j/b) b,Nat.mod_add_div] using h.mult (j%b) (j/b)

theorem Repeats.op (h : Repeats b u) (P : ℤ[X]) : Repeats b (act P u) := by
  rw [repeats_iff, act_swap,repeats_iff.mp h,act_nil]

theorem block_difference (b a : ℕ) : delta (a*b) = block b a * delta b := by
  unfold delta block
  simp only [Nat.mul_comm _ b,pow_mul]
  exact (geom_sum_mul (X^b : ℤ[X]) a).symm

theorem act_block (b a : ℕ) (u : Seq R) (i : ℕ) :
    act (block b a) u i = ∑ j ∈ range a, u (i+j*b) := by
  simp only [block,act_sum,Finset.sum_apply,act_Xpow]

theorem Repeats.block_sum (h : Repeats b u) (a i : ℕ) :
    act (block b a) u i = (a:R) * u i := by
  simp [act_block,h.mult]

theorem Repeats.block_pow (h : Repeats b u) (a k i : ℕ) :
    act (block b a ^ k) u i = (a:R)^k * u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [act_pow,(h.op _).block_sum,ih,pow_succ',mul_assoc]

theorem long_difference (h : Repeats b (act (delta b ^ k) u)) (a i : ℕ) :
    act (delta (a*b) ^ k) u i = (a:R)^k * act (delta b ^ k) u i := by
  rw [block_difference, mul_pow, act_mul]
  exact h.block_pow _ _ _

theorem top_repeats (h : act (delta b ^ (k+1)) u = 0) :
    Repeats b (act (delta b ^ k) u) := repeats_iff.mpr (by rwa [act_pow] at h)

end

end Symmetry
