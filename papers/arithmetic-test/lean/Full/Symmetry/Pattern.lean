import Symmetry.Period
import Obstruction.Expansion

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A concrete choice among the four allowed residue patterns.
Adding (X^29−1)(19−28X+10X²) kills its first four moments exactly. -/

def pattern (i : ℕ) : ℤ :=
  if i < 18 then if i ∈ [0,1,2,3,6,8,13,14,15] then 1 else -1 else 0

def profile := Obstruction.polynomial 18 pattern
def repair : ℤ[X] := C 19 - C 28 * X + C 10 * X^2

theorem pattern_size (i : ℕ) : |pattern i| ≤ 1 := by
  unfold pattern
  split_ifs <;> norm_num

theorem pattern_balance : ∑ i ∈ range 29, pattern i = 0 := by decide

theorem profile_pairing (u : Seq ℝ) :
    act profile u 0 = ∑ i ∈ range 29, (pattern i : ℝ) * u i := by
  unfold profile Obstruction.polynomial
  rw [act_sum,Finset.sum_apply]
  refine Eq.trans ?_ (sum_subset (range_mono (by decide : 18 ≤ 29)) ?_)
  · apply sum_congr rfl
    intro i _
    rw [act_mul,act_C,act_Xpow,zero_add]
  · intro j _ hj
    simp [pattern, show ¬j < 18 by simpa using hj]

def adjusted (i : ℕ) : ℤ :=
  pattern i + (if i=29 then 19 else if i=30 then -28 else if i=31 then 10 else 0) -
    (if i=0 then 19 else if i=1 then -28 else if i=2 then 10 else 0)

theorem adjusted_order : Obstruction.Order 32 adjusted 4 := by
  intro t ht
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases ht' with rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 600000 in
theorem adjusted_poly : Obstruction.polynomial 32 adjusted = profile + delta 29 * repair := by
  let step := fun i : ℕ => if i=0 then (19:ℤ) else if i=1 then -28 else if i=2 then 10 else 0
  have expr (i : ℕ) : adjusted i = pattern i +
      (if 29 ≤ i then step (i-29) else 0) - step i := by
    unfold adjusted step
    split_ifs <;> first | rfl | omega
  have h0 : Obstruction.polynomial 32 step = repair := by
    have q : Obstruction.polynomial 32 step = Obstruction.polynomial 3 step := by
      symm
      apply sum_subset (range_mono (by decide : 3 ≤ 32))
      intro i _ h
      rw [mem_range] at h
      simp [step,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
    rw [q,Obstruction.polynomial,repair]
    simp [sum_range_succ,step]
    ring
  have h1 : Obstruction.polynomial 32 (fun i => if 29 ≤ i then step (i-29) else 0) =
      X^29 * repair := by
    rw [Obstruction.polynomial,show 32=29+3 by decide,sum_range_add]
    rw [sum_eq_zero (s := range 29)
      (by intro i hi; simp [not_le.mpr (mem_range.mp hi)]),zero_add,repair]
    simp [sum_range_succ,step]
    ring
  have h2 : Obstruction.polynomial 32 pattern = profile := by
    unfold profile Obstruction.polynomial
    symm
    apply sum_subset (range_mono (by decide : 18 ≤ 32))
    intro i _ h
    simp [pattern,show ¬i < 18 by simpa using h]
  calc
    _ = Obstruction.polynomial 32 pattern +
      Obstruction.polynomial 32 (fun i => if 29 ≤ i then step (i-29) else 0) -
      Obstruction.polynomial 32 step := by
        simp only [Obstruction.polynomial,expr,map_add,map_sub,add_mul,sub_mul,
          sum_sub_distrib,sum_add_distrib]
    _ = _ := by rw [h2,h1,h0,delta]; ring

theorem profile_order : delta 1 ^ 4 ∣ profile + delta 29 * repair := by
  rw [← adjusted_poly]
  simpa only [delta,pow_one,Obstruction.D] using adjusted_order.dvd

end

end Symmetry
