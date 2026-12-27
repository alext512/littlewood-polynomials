import Symmetry.Size

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! A polynomial modulo the integers on a finite progression.
Backward sampling takes differences from the other endpoint. -/

variable {k d b i n : ℕ} {u : Seq ℝ} {g : Seq ℤ}

def liftZ (g : Seq ℤ) : Seq ℝ := fun i => (g i : ℝ)
def Plain (k : ℕ) (u : Seq ℝ) : Prop := act ((delta 1)^k) u = 0

def sampleAt (back : Bool) (x b i : ℕ) := if back then x - i*b else x + i*b

theorem Plain.step (h : Plain k u) (b : ℕ) : act ((delta b)^k) u = 0 :=
  act_kill (pow_dvd_pow_of_dvd (delta_one b) k) h

theorem Plain.integral {A : ℤ[X]} (f : Plain k (u - liftZ g))
    (d : delta 1 ^ k ∣ A) : act A u = liftZ (act A g) := by
  have t := act_kill d f
  rw [act_minus,sub_eq_zero] at t
  exact t.trans (act_cast _ _)

theorem sample_forward (u : Seq ℝ) (x b k i : ℕ) :
    act (delta 1 ^ k) (fun j => u (x+j*b)) i =
    act (delta b ^ k) u (x+i*b) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [act_pow,act_delta,act_pow,act_delta,ih,ih,Nat.succ_mul, Nat.add_assoc]

theorem sample_reverse (u : Seq ℝ) (x b k i : ℕ) (h : (i+k)*b ≤ x) :
    act (delta 1 ^ k) (fun j => u (x-j*b)) i =
    (-1:ℝ)^k * act (delta b ^ k) u (x - (i+k)*b) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have t : i+1+k = i+(k+1) := by omega
    have q : (i+(k+1))*b = (i+k)*b + b := by rw [← Nat.add_assoc,Nat.succ_mul]
    rw [act_pow,act_delta,act_pow,act_delta,ih _ (by rw [t]; exact h),
      ih _ (by omega), t, show x-(i+(k+1))*b+b = x-(i+k)*b by omega, pow_succ]
    ring

theorem sample_plain (h : Plain k u) (back : Bool) (x b : ℕ)
    (hp : back = true → (i+k)*b ≤ x) :
    act (delta 1 ^ k) (u ∘ sampleAt back x b) i = 0 := by
  cases back
  · simpa only [Function.comp_def,sampleAt,Bool.false_eq_true,if_false] using
      (sample_forward u x b k i).trans (congrFun (h.step b) _)
  · change act (delta 1 ^ k) (fun j => u (x-j*b)) i = _
    rw [sample_reverse _ _ _ _ _ (hp rfl),h.step,Pi.zero_apply,mul_zero]

theorem sample_integral {A : ℤ[X]} (f : Plain k (u - liftZ g))
    (d : delta 1 ^ k ∣ A) (back : Bool) (x b : ℕ)
    (fit : back = true → A.natDegree*b ≤ x) :
    ∃ z : ℤ, act A (u ∘ sampleAt back x b) 0 = (z:ℝ) := by
  by_cases q : A = 0
  · exact ⟨0, by simp [q]⟩
  let s := sampleAt back x b
  have h : act A ((u - liftZ g) ∘ s) 0 = 0 := by
    refine act_factor (n := A.natDegree+1) d q ?_ (by omega)
    intro i hi
    have t : (delta 1 ^ k).natDegree = k := by
      rw [natDegree_pow, delta_degree (by decide : 0 < 1),mul_one]
    rw [t] at hi
    exact sample_plain f back x b (fun e =>
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hi)).trans (fit e))
  change act A ((u ∘ s) - liftZ (g ∘ s)) 0 = 0 at h
  rw [act_minus,Pi.sub_apply,sub_eq_zero] at h
  exact ⟨act A (g ∘ s) 0,h.trans (congrFun (act_cast A (g ∘ s)) 0)⟩

end

end Symmetry
