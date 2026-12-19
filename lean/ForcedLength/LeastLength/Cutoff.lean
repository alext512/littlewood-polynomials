import LeastLength.Rows

namespace LeastLength
open Finset

/-! An integer proof of the cutoff. The factor 2 in the exponent
will also control the completed graph for k = 1. -/

variable {k u : ℕ} {r : Row}

theorem square_le_pow (hc : 4 ≤ u) : u ^ 2 ≤ 2 ^ u := by
  induction u, hc using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_right n hn]

theorem past_cutoff (hk : 0 < k) (hu : cutoff k < u) :
    u < 2 ^ (u / (3*k)) := by
  have hp : 0 < 3*k := Nat.mul_pos (by decide) hk
  let c := u / (3*k)
  have hc : 5*k ≤ c := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold cutoff at hu
    nlinarith
  have h : 4 ≤ c := by omega
  calc
    u < 3*k*(c+1) := Nat.lt_mul_div_succ u hp
    _ ≤ c ^ 2 := by nlinarith [Nat.mul_le_mul_right c hc]
    _ ≤ 2 ^ c := square_le_pow h

theorem excluded (hk : 0 < k) (hr : Valid r) (hu : cutoff k < power r) :
    r.1 ^ (2*k) < 2 ^ ph r := by
  let c := power r / (3*k)
  have hl : r.1 < 2 ^ c := hr.le_power.trans_lt (past_cutoff hk hu)
  have he : c * (2*k) ≤ ph r := by
    have hc : c * (3*k) ≤ power r := Nat.div_mul_le_self _ _
    nlinarith [hr.ph_bound]
  calc
    r.1 ^ (2*k) < (2 ^ c) ^ (2*k) := Nat.pow_lt_pow_left hl (by omega)
    _ = 2 ^ (c * (2*k)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ph r := Nat.pow_le_pow_right (by decide) he

theorem excluded_at_two (hk : 0 < k) (hr : Valid r) (hu : cutoff k < power r) :
    r.1 ^ k < 2 ^ ph r :=
  (Nat.pow_le_pow_right hr.pos (by omega : k ≤ 2*k)).trans_lt (excluded hk hr hu)

theorem second_automatic {n B : ℕ} (hk : 0 < k) (hr : Valid r)
    (hu : cutoff k < power r) (h : 2*k ≤ B*n) :
    k ^ ph r * r.1 ^ k ≤ (B*n) ^ ph r := by
  calc
    k ^ ph r * r.1 ^ k ≤ k ^ ph r * 2 ^ ph r :=
      Nat.mul_le_mul_left _ (excluded_at_two hk hr hu).le
    _ = (2*k) ^ ph r := by rw [← mul_pow, mul_comm k]
    _ ≤ (B*n) ^ ph r := Nat.pow_le_pow_left h _

end LeastLength
