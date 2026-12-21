import Reflection.Sites

open Finset
namespace Reflection

/-- Only the residue and a relaxed upper bound in (11) are needed. -/
structure Layout (n m D : ℕ) : Prop where
  odd : Odd m
  residue : n % (6*m) = 2*m
  upper : n < 2*(3*m)*D

variable {n m D i : ℕ}

theorem from_six (hm : Odd m) (res : n%(6*m) = 2*m)
    (bound : 100*n < 168*((3*m)*D)) : Layout n m D := by
  refine ⟨hm,res,?_⟩
  rw [Nat.mul_assoc]
  omega

namespace Layout
variable (h : Layout n m D)
include h

theorem pos : 0 < m := by
  obtain ⟨_,ho⟩ := h.odd
  omega

theorem length_pos : 0 < n := by
  have t := Nat.mod_le n (6*m)
  rw [h.residue] at t
  have := h.pos
  omega

theorem scale_pos : 0 < D := by
  by_contra! e
  have t := h.upper
  rw [show D = 0 by omega, mul_zero] at t
  omega

theorem split : ∃ t, t < D ∧ n = 2*m + (3*m)*(2*t) := by
  have e := Nat.mod_add_div n (6*m)
  rw [h.residue] at e
  refine ⟨n/(6*m), ?_, ?_⟩
  · have hm := h.pos
    have up := h.upper
    rw [show 2*(3*m) = 6*m by ring] at up
    exact (Nat.mul_lt_mul_left (by omega : 0 < 6*m)).mp (by omega)
  · exact e.symm.trans (by ring)

theorem counts (hi : i < m) :
    ∃ t, t < D ∧ (sites n (3*m) i).card = 2*t+1 ∧
      (sites n (3*m) (i+m)).card = 2*t+1 ∧
      (sites n (3*m) (i+2*m)).card = 2*t := by
  obtain ⟨t,ht,eq⟩ := h.split
  refine ⟨t,ht,?_⟩
  rw [eq, count_periods (by omega : 2*m ≤ 3*m) (show i < 3*m by omega),
    count_periods (by omega : 2*m ≤ 3*m) (show i+m < 3*m by omega),
    count_periods (by omega : 2*m ≤ 3*m) (show i+2*m < 3*m by omega),
    if_pos (show i < 2*m by omega), if_pos (show i+m < 2*m by omega),
    if_neg (show ¬i+2*m < 2*m by omega)]
  omega

theorem center : n ≡ m/2+m+m/2+1 [MOD 3*m] := by
  obtain ⟨t,_,e⟩ := h.split
  have mid := h.odd
  obtain ⟨k,hk⟩ := mid
  rw [show m/2+m+m/2+1 = 2*m by omega, e]
  exact Nat.add_mul_mod_self_left _ _ _

end Layout
end Reflection
