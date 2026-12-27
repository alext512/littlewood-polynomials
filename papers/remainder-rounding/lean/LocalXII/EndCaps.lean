import LocalXII.GeoBus
import LocalXII.ReadBook

namespace LocalXII
open Polynomial Finset Arithmetic
noncomputable section

namespace Circuit
open Compression
open scoped Classical
variable {B : Type} [CommRing B] {ι κ τ α : Type} {s m D n j e a b R : ℕ}
open SignReserve Schedule Input
variable {K : Type} [CommRing K] {P Q : K[X]} {d : ℕ} {mode : Option ℤ}
theorem span_ones (m : ℕ) (ev : K[X] →+* B) (h : m ≤ n) :
    ev (pack m (fun _ => (1:K))) = runAt (ev X) n m := by
  rw [(compact _ h).2,pack,_root_.map_sum,geometric]
  simp

theorem swap_ones (h : m ≤ n) :
    reflect (n-1) (pack m (fun _ => (1:K))) =
      X^(n-m) * pack m (fun _ => (1:K)) := by
  by_cases z : n = 0
  · simp [show m = 0 by omega,pack]
  ext i
  rw [coeff_reflect,coeff_X_pow_mul',Compression.site,Compression.site]
  by_cases small : i < n
  · rw [revAt_le (by omega)]
    split_ifs <;> first | rfl | omega
  · rw [revAt_eq_self_of_lt (by omega)]
    split_ifs <;> first | rfl | omega

def emptyRun (ev : ℤ[X] →+* B) (n : ℕ) (mode : Option ℤ) :=
  let m := extent n mode
  let z := runAt (ev X) n m
  match mode with
  | none => z
  | some σ => z + ev (C σ)* (raisedAt (ev X) n (n-m) * z)

theorem ev_blank (ev : ℤ[X] →+* B) (n : ℕ) (mode : Option ℤ) :
    ev (blank n mode) = emptyRun ev n mode := by
  have h := extent_le n mode
  unfold blank seed emptyRun
  cases mode with
  | none => exact span_ones _ ev h
  | some σ =>
    simp only [Int.cast_id,mix,swap_ones h,_root_.map_add,_root_.map_mul,_root_.map_pow,span_ones _ ev h,
      (compact (ev X) (Nat.sub_le n (extent n (some σ)))).1]

theorem distribute {α : Type} (I : Finset α) (F : α → K[X]) (n : ℕ) :
    reflect n (∑ i ∈ I, F i) = ∑ i ∈ I, reflect n (F i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a r h ih => rw [sum_insert h,sum_insert h,reflect_add,ih]

def rear (ev : K[X] →+* B) (n d : ℕ) (Q : K[X]) :=
  ∑ i ∈ range d, ev (C (Q.coeff i)) * raisedAt (ev X) n (n-1-i)

theorem ev_rear (ev : K[X] →+* B) (h : d ≤ n) (ok : pack d Q.coeff = Q) :
    ev (reflect (n-1) Q) = rear ev n d Q := by
  conv_lhs => rw [← ok,pack,distribute,_root_.map_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := mem_range.mp hi
  rw [reflect_C_mul_X_pow,revAt_le (by omega),_root_.map_mul,_root_.map_pow]
  exact congrArg (ev (C (Q.coeff i)) * ·) (compact (ev X) ((Nat.sub_le _ _).trans (Nat.sub_le n 1))).1.symm

end Circuit

end
end LocalXII
