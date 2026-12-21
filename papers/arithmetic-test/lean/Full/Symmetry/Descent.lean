import Symmetry.Power29
import Symmetry.LargeStep

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The sum of a step-29 difference on a full cycle vanishes. The
identity below lets one lower the order of the divisibility one step at
a time, without changing its modulus. -/

variable {a b k e L : ℕ} {u : Seq ℤ}

theorem block_center (b a : ℕ) :
    delta b ∣ C (a:ℤ) - block b a := by
  have t : C (a:ℤ) = ∑ _ ∈ range a, (1:ℤ[X]) := by simp
  rw [t,block,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [← neg_sub]
  exact dvd_neg.mpr (delta_dvd (dvd_mul_left b i))

theorem cancel_coprime {z : ℤ} (h : Nat.Coprime 29 L)
    (d : (29:ℤ)^e ∣ (L:ℤ)*z) : (29:ℤ)^e ∣ z := by
  have e29 : (29:ℤ)^e = ((29^e:ℕ):ℤ) := by simp
  rw [e29,Int.natCast_dvd] at d ⊢
  rw [Int.natAbs_mul,Int.natAbs_natCast] at d
  exact (h.pow_left e).dvd_of_dvd_mul_left d

theorem lower_divisibility (h : Repeats (29*L) u) (cop : Nat.Coprime 29 L)
    (d : Multiple ((29:ℤ)^e) (act (delta 29 ^ k) u)) :
    Multiple ((29:ℤ)^e) (act (delta 29) u) := by
  induction k with
  | zero =>
    rw [pow_zero,act_one] at d
    exact d.op _
  | succ k ih =>
    cases k with
    | zero => simpa only [zero_add,pow_one] using d
    | succ k =>
      apply ih
      rw [pow_succ',act_mul] at d
      have t := d.factor (block_center 29 L)
      have z : act (block 29 L) (act (delta 29 ^ (k+1)) u) = 0 := by
        rw [← act_mul,pow_succ',← mul_assoc,← block_difference,
          Nat.mul_comm L 29, mul_comm,act_mul,repeats_iff.mp h,act_nil]
      rw [act_sub,z,sub_zero] at t
      intro i
      exact cancel_coprime cop (by simpa only [act_C,Int.cast_id] using t i)

theorem multiple_zero {z : ℤ} (d : (29:ℤ)^e ∣ z)
    (small : |(z:ℝ)| < 29^e) : z = 0 := by
  have sm : |z| < (29:ℤ)^e := by exact_mod_cast small
  by_contra no
  have h := Int.le_of_dvd (abs_pos.mpr no) ((dvd_abs _ _).mpr d)
  exact not_le.mpr sm h

theorem force_period {M : ℝ} (h : Repeats (29*L) u)
    (cop : Nat.Coprime 29 L) (pos : 0 < L)
    (d : Multiple ((29:ℤ)^e) (act (delta 29 ^ k) u))
    (small : ∀ i < 29*L, |(u i:ℝ)| ≤ M) (gap : 2*M < 29^e) :
    Repeats 29 u := by
  have all : ∀ i, |(u i:ℝ)| ≤ M := by
    intro i
    rw [h.remainder i]
    exact small _ (Nat.mod_lt i (by positivity : 0 < 29*L))
  intro i
  apply sub_eq_zero.mp
  apply multiple_zero (e := e)
  · rw [← act_delta]
    exact lower_divisibility h cop d i
  · rw [Int.cast_sub]
    apply lt_of_le_of_lt (abs_sub _ _)
    linarith [all (i+29),all i]

end

end Symmetry
