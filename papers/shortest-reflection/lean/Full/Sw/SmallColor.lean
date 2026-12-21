import Sw.SmallCenter

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
def free (i : ℕ) := 2*m ≤ i%q
instance (i : ℕ) : Decidable (free i) := by unfold free; infer_instance

def cold (i : ℕ) : ℕ := if free i then 9 else 3

theorem cold_eq (hv : q ∣ b) : cold (i+b) = cold i := by
  simp only [cold,free,Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,add_zero,Nat.mod_mod]

def principal := rolled q marks
def bias (y : Word) (i : ℕ) := ((cold i:ℤ)-5)*y i
def share (y : Word) (i : ℕ) := (cold i:ℤ)*y i

theorem primary_per : Wraps q principal := roll_period _ _
theorem primary_sum : ZeroSum 3 m principal := by
  refine Wraps.no_average primary_per ?_ (by decide)
  intro j hj
  have a : ∀ i < 3, principal (m*i+j) = trio i := by
    intro i hi
    rw [principal,rolled,Nat.mod_eq_of_lt (by unfold m q at *; omega)]
    exact tiles_at _ hj _
  exact (sum_congr rfl fun i hi => a i (mem_range.mp hi)).trans (by norm_num [sum_range_succ,trio])

theorem primary_max (i : ℕ) : |principal i| ≤ if free i then (0:ℤ) else 1 := by
  unfold principal rolled free marks tiles trio
  split_ifs <;> simp_all <;> unfold m q at * <;> omega

theorem principal_reads : poly q principal = poly q marks :=
  sum_congr rfl fun i hi => by rw [principal,rolled,Nat.mod_eq_of_lt (mem_range.mp hi)]

theorem bias_per (h : Wraps m y) : Wraps q (bias y) := by
  intro i
  rw [bias,bias,cold_eq (dvd_refl q),show y (i+q) = y i from h.times 3 i]

theorem bias_sum (h : Wraps m y) : ZeroSum 3 m (bias y) := by
  refine Wraps.no_average (bias_per h) ?_ (by decide)
  intro j hj
  have a (i : ℕ) (u : i < 3) : bias y (m*i+j) =
      ((if i=2 then (4:ℤ) else -2)*y j) := by
    rw [bias,add_comm,h.times]
    unfold cold free
    split_ifs <;> norm_num <;> unfold m q at * <;> omega
  rw [sum_congr rfl (fun i hi => a i (mem_range.mp hi))]
  norm_num [sum_range_succ]
  ring

theorem share_eq (F : ℤ[X]) (y : Word) :
    tint (share y) F = C 5 * tint y F + tint (bias y) F := by
  ext i
  simp only [coeff_add,coeff_C_mul,tint_coeff,bias,share]
  ring

theorem share_bound (h : Bounded F y) (i : ℕ) :
    |share y i| ≤ (cold i:ℤ)*18 := by
  rw [share,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h.bound i) (Nat.cast_nonneg _)

end Little

end
end Shortest.Frequency
