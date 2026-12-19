import Obstruction.Block

namespace Obstruction
open Finset

/-! A unit shift acts by Pascal addition. Every prefix of the
binomial congruences is invariant under translation in either direction. -/

variable {n s r b t : ℕ} {u z : Word}

def shifted (u : Word) (b t : ℕ) :=
  ∑ j ∈ range 18, u j * ((b+j).choose t : ℤ)
def Prefix (u : Word) (b r : ℕ) := ∀ t < r, (29:ℤ) ∣ shifted u b t

structure Pattern (u : Word) (r : ℕ) : Prop where
  signs : Signs 18 u
  balance : ∑ i ∈ range 18, u i = 0
  vanish : ∀ t < r, (29:ℤ) ∣ column 18 u t

theorem shift_zero (u : Word) (b : ℕ) : shifted u b 0 = ∑ j ∈ range 18, u j := by
  simp [shifted]

theorem pascal (u : Word) (b t : ℕ) :
    shifted u (b+1) (t+1) = shifted u b t + shifted u b (t+1) := by
  rw [shifted, shifted, shifted, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show b+1+j = (b+j)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, mul_add]

theorem unit_shift : Prefix u (b+1) r ↔ Prefix u b r := by
  constructor
  · intro test t ht
    induction t with
    | zero => simpa only [shift_zero] using test 0 ht
    | succ t ih =>
      have a := test (t+1) ht
      rw [pascal] at a
      exact (dvd_add_right (ih (by omega))).mp a
  · intro test t ht
    cases t with
    | zero => simpa only [shift_zero] using test 0 ht
    | succ t =>
      rw [pascal]
      exact dvd_add (test t (by omega)) (test _ ht)

theorem shift_iff (b : ℕ) : Prefix u b r ↔ ∀ t < r, (29:ℤ) ∣ column 18 u t := by
  induction b with
  | zero => simp [Prefix,shifted,column]
  | succ b ih => exact unit_shift.trans ih

theorem projection (h : Layout n s) (a : Allowed 29 n s r z) :
    Pattern (readBlock n z) r := by
  have out := support a h
  refine ⟨block_signs a h,(compress_sum out).symm.trans a.balance,
    (shift_iff (offset n)).mp ?_⟩
  intro t ht
  have e := a.vanish t ht
  rw [column, compress out (fun i => (i.choose t:ℤ))] at e
  exact e

theorem realize_vector (h : Layout n s) (a : Pattern u r) :
    Allowed 29 n s r (fill n u) := by
  have out := fill_supported n u
  refine ⟨?_,fun i hi => (fill_constraints h a.signs hi).1,
      fun i hi => (fill_constraints h a.signs hi).2,?_⟩
  · rw [compress_sum out, ← a.balance]
    exact sum_congr rfl (fun _ hi => fill_read n u (mem_range.mp hi))
  · intro t ht
    have d := (shift_iff (offset n)).mpr a.vanish t ht
    rw [column, compress out (fun i => (i.choose t:ℤ))]
    convert d using 1
    exact sum_congr rfl (fun _ hi => by rw [fill_read n u (mem_range.mp hi)])

end Obstruction
