import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! Integer polynomial difference operators on one-sided sequences. -/

abbrev Seq (R : Type) := ℕ → R
def delta (d : ℕ) : ℤ[X] := X^d - 1

variable {R : Type} [CommRing R]

def act (A : ℤ[X]) (u : Seq R) : Seq R :=
  fun i => A.sum fun j c => (c : R) * u (i+j)

theorem act_range (A : ℤ[X]) (u : Seq R) (i : ℕ) {n : ℕ} (h : A.natDegree < n) :
    act A u i = ∑ j ∈ range n, (A.coeff j : R) * u (i+j) := by
  exact A.sum_over_range' (f := fun j c => (c : R) * u (i+j)) (by simp) n h

theorem act_congr {u v : Seq R} {A : ℤ[X]} {i : ℕ}
    (h : ∀ j ≤ A.natDegree, u (i+j) = v (i+j)) : act A u i = act A v i := by
  rw [act_range A u i (Nat.lt_succ_self _), act_range A v i (Nat.lt_succ_self _)]
  exact sum_congr rfl fun j hj => by rw [h _ (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem act_add (A B : ℤ[X]) (u : Seq R) :
    act (A+B) u = act A u + act B u := by
  funext i
  exact sum_add_index A B (fun j c => (c : R) * u (i+j)) (by simp) (by simp [add_mul])

@[simp] theorem act_zero (u : Seq R) : act 0 u = 0 := by
  funext i
  simp [act]

theorem act_sub (A B : ℤ[X]) (u : Seq R) :
    act (A-B) u = act A u - act B u := by
  rw [eq_sub_iff_add_eq, ← act_add, sub_add_cancel]

theorem act_sum {ι : Type} (s : Finset ι) (f : ι → ℤ[X]) (u : Seq R) :
    act (∑ i ∈ s, f i) u = ∑ i ∈ s, act (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s e ih => rw [sum_insert e, sum_insert e, act_add, ih]

theorem act_mono (j : ℕ) (c : ℤ) (u : Seq R) (i : ℕ) :
    act (monomial j c) u i = (c:R) * u (i+j) := by
  exact sum_monomial_index c (fun j c => (c:R) * u (i+j)) (by simp)

theorem act_C (c : ℤ) (u : Seq R) (i : ℕ) : act (C c) u i = (c:R)*u i := by
  exact (act_mono 0 c u i).trans (by rw [Nat.add_zero])

@[simp] theorem act_one (u : Seq R) : act 1 u = u := by
  funext i
  simpa using act_C 1 u i

theorem act_Xpow (d : ℕ) (u : Seq R) (i : ℕ) : act (X^d) u i = u (i+d) := by
  simpa [← C_mul_X_pow_eq_monomial] using act_mono d 1 u i

theorem act_delta (d : ℕ) (u : Seq R) (i : ℕ) :
    act (delta d) u i = u (i+d) - u i := by
  rw [delta, act_sub, act_one, Pi.sub_apply, act_Xpow]

theorem act_plus (A : ℤ[X]) (u v : Seq R) : act A (u+v) = act A u + act A v := by
  funext i
  simp [act, Polynomial.sum, mul_add, sum_add_distrib]

@[simp] theorem act_nil (A : ℤ[X]) : act A (0 : Seq R) = 0 := by
  funext i
  simp [act, Polynomial.sum]

theorem act_minus (A : ℤ[X]) (u v : Seq R) : act A (u-v) = act A u - act A v := by
  rw [eq_sub_iff_add_eq, ← act_plus, sub_add_cancel]

theorem act_sumSeq {ι : Type} (s : Finset ι) (f : ι → Seq R) (A : ℤ[X]) :
    act A (∑ i ∈ s, f i) = ∑ i ∈ s, act A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s e ih => rw [sum_insert e, sum_insert e, act_plus, ih]

theorem act_mul (A B : ℤ[X]) (u : Seq R) : act (A*B) u = act A (act B u) := by
  induction A using Polynomial.induction_on' with
  | add a b ia ib => rw [add_mul,act_add,ia,ib,act_add]
  | monomial j c =>
    induction B using Polynomial.induction_on' with
    | add a b ia ib => rw [mul_add,act_add,ia,ib,act_add,act_plus]
    | monomial m a =>
      funext i
      rw [monomial_mul_monomial, act_mono, act_mono, act_mono, Int.cast_mul,
        mul_assoc, Nat.add_assoc]

theorem act_swap (A B : ℤ[X]) (u : Seq R) :
    act A (act B u) = act B (act A u) := by rw [← act_mul, mul_comm, act_mul]

theorem act_shift (A : ℤ[X]) (u : Seq R) (i j : ℕ) :
    act A (fun r => u (r+j)) i = act A u (i+j) := by
  rw [show (fun r => u (r+j)) = act (X^j) u by funext r; exact (act_Xpow j u r).symm]
  rw [act_swap,act_Xpow]

theorem act_kill {A B : ℤ[X]} {u : Seq R} (d : A ∣ B) (h : act A u = 0) :
    act B u = 0 := by
  obtain ⟨Q,rfl⟩ := d
  rw [mul_comm,act_mul,h,act_nil]

theorem act_pow (A : ℤ[X]) (k : ℕ) (u : Seq R) :
    act (A^(k+1)) u = act A (act (A^k) u) := by rw [pow_succ',act_mul]

theorem act_cast (A : ℤ[X]) (u : Seq ℤ) :
    act A (fun i => (u i : R)) = fun i => (act A u i : R) := by
  funext i
  simp [act,Polynomial.sum]

end

end Symmetry
