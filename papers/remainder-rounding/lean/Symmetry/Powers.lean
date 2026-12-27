import Symmetry.Split
import Obstruction.Expansion

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Ordinary powers are killed by forward differences. This also
gives the converse to the binomial-basis argument for integer words. -/

variable {R : Type} [CommRing R] {k t n : ℕ}

theorem difference_linear (u : Seq R) (k i : ℕ) :
    act (delta 1 ^ (k+1)) (fun j => (j:R)*u j) i =
      ((i:R)+((k:R)+1))*act (delta 1 ^ (k+1)) u i +
        ((k:R)+1)*act (delta 1 ^ k) u i := by
  induction k generalizing i with
  | zero =>
    simp only [zero_add,pow_one,pow_zero,act_one,act_delta,Nat.cast_add,
      Nat.cast_one,Nat.cast_zero]
    ring
  | succ k ih =>
    rw [act_pow,act_delta,ih,ih, act_pow (delta 1) (k+1) u,act_delta]
    simp only [act_pow (delta 1) k u, act_delta,Nat.cast_add,Nat.cast_one]
    ring

theorem difference_next {u : Seq R} (h : act (delta 1 ^ k) u = 0) :
    act (delta 1 ^ (k+1)) (fun j => (j:R)*u j) = 0 := by
  funext i
  rw [difference_linear, act_pow,h,act_nil]
  simp

theorem power_order (ht : t < k) :
    act (delta 1 ^ k) (fun j => (j:R)^t) = 0 := by
  apply act_kill (pow_dvd_pow _ (show t+1 ≤ k from ht))
  clear ht
  induction t with
  | zero =>
    funext j
    simp [act_delta]
  | succ t ih =>
    simpa only [pow_succ'] using difference_next ih

theorem powers_plain {ι : Type} (s : Finset ι) (c : ℝ) (A : ι → ℝ) (t : ι → ℕ)
    (low : ∀ i ∈ s, t i < k) :
    Plain k (fun j => c * ∑ i ∈ s, A i * (j:ℝ)^t i) := by
  have E : (fun j : ℕ => c * ∑ i ∈ s, A i * (j:ℝ)^t i) =
      c • (∑ i ∈ s, A i • (fun j => (j:ℝ)^t i : Seq ℝ)) := by
    funext j
    simp [Finset.sum_apply]
  rw [Plain,E,act_scale,act_sumSeq]
  rw [sum_eq_zero (by intro i hi; rw [act_scale,power_order (low i hi),smul_zero]),smul_zero]

theorem integer_moment (n : ℕ) (u : Obstruction.Word) (t : ℕ) :
    act (Obstruction.polynomial n u) (fun j => (j:ℤ)^t) 0 = Obstruction.moment n u t := by
  simp only [Obstruction.polynomial,Obstruction.moment,act_sum,sum_apply,
    act_mul,act_C,act_Xpow,Int.cast_id, zero_add]

theorem divisibility {u : Obstruction.Word} : Obstruction.Order n u k ↔
    ((X:ℤ[X])-1)^k ∣ Obstruction.polynomial n u := by
  refine ⟨Obstruction.Order.dvd,?_⟩
  intro h i hi
  rw [← integer_moment]
  have d : delta 1 ^ k ∣ Obstruction.polynomial n u := by simpa [delta] using h
  rw [act_kill d (power_order hi)]
  rfl

end

end Symmetry
