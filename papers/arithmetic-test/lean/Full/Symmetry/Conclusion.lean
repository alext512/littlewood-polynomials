import Symmetry.Test
import Obstruction.Obstruction

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The length and the order are fixed before the word is chosen.
Both versions of the conjecture fail at the same maximum. -/

open Obstruction

structure Failure (n k : ℕ) : Prop where
  length : 0 < n
  order : 0 < k
  even : k % 2 = 0
  maximum : IsGreatest {j | Attainable n j} k
  maximumExact : IsGreatest {j | Precisely n j} k
  forced : ∀ u, Signs n u → Order n u k → Exact n u k ∧ ¬Symmetric n u
  excluded : ¬ ∃ u, Signs n u ∧ Order n u k ∧ Reflected n k u

structure Four (n s : ℕ) : Prop where
  number : candidates.card = 4
  cover : ∀ u, Signs n u → Order n u (28*s+4) →
    ∃! S, S ∈ candidates ∧ Reads 29 n s u (vector n S)
  examples : ∀ S ∈ candidates, ∃ u, Signs n u ∧ Exact n u (28*s+4) ∧
    ¬Symmetric n u ∧ Reads 29 n s u (vector n S)
  equal : ∀ S ∈ candidates, ∀ T ∈ candidates,
    (Orbit.profileWords n s S).card = (Orbit.profileWords n s T).card
  many : ∀ S ∈ candidates, 2^(n/8) ≤ (Orbit.profileWords n s S).card

variable {t s k L Z n : ℕ}

theorem frame_failure (h : Frame t s k L Z n) : Failure n k := by
  have e := h.order
  subst k
  obtain ⟨le,exactMax,excl,_⟩ := Obstruction.maximum h.layout (has_signs h)
  refine ⟨by have := h.big; omega,h.k_pos,by omega,le,exactMax,?_,excl⟩
  intro u sig ord
  have a := at_bound h.layout sig ord
  exact ⟨a.1,a.2.1⟩

theorem frame_profiles (h : Frame t s k L Z n) : Four n s := by
  have e := h.order
  subst k
  exact ⟨candidates_card, fun _ sg ho => read_unique h.layout sg ho,
    Orbit.all_profiles h.layout (has_signs h),
    fun _ e _ f => Orbit.equal_groups h.layout e f,fun _ e => count_signs h e⟩

def orderAt (t : ℕ) := 28*(135488*t)+4

theorem family (t : ℕ) (p : 0 < t) (ht : 8 ∣ t) :
    let s := 135488*t
    let n := lengthAt t
    n%2 = 0 ∧ n%29 = 18 ∧ 3*29^(s+1) ≤ 2*n ∧ 3*n < 5*29^(s+1) ∧
    Failure n (28*s+4) ∧ Four n s := by
  have a := family_frame p ht
  exact ⟨a.even,a.rem,a.lo,a.hi,frame_failure a,frame_profiles a⟩

theorem unbounded (b : ℕ) :
    ∃ n k, b < n ∧ b < k ∧ Failure n k ∧ ∃ s, k = 28*s+4 ∧ Four n s := by
  let t := 8*(b+1)
  have f := family_frame (t := t) (by unfold t; omega) (dvd_mul_right _ _)
  have lt := (Nat.lt_two_pow_self (n := 657000*t)).trans_le f.lower
  refine ⟨_,_,?_,?_,frame_failure f,_,rfl,frame_profiles f⟩ <;> unfold t at * <;> omega

theorem counterexample : Failure (lengthAt 8) 30349316 := by
  exact frame_failure (family_frame (t := 8) (by decide) (by decide))

end

end Symmetry
