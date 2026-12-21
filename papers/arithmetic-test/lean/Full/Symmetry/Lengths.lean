import Symmetry.Base
import Symmetry.Margins

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The selected length and its two simultaneous divisibility conditions.
The product in basic may be replaced by any L satisfying Base. -/

def mass (s : ℕ) := 29^(s+1)
def spacing (t Z : ℕ) := Z*2^(28*t)
def selectN (A N : ℕ) := A * (29*(3*N/(58*A)+1)+18)
def lengthAt (t : ℕ) := selectN (spacing t (enlarge basic)) (mass (135488*t))

variable {t s k L Z A N n : ℕ}

theorem spacing_mod (t : ℕ) (h : Z%29 = 1) : spacing t Z % 29 = 1 := by
  have two : (2:ℕ)^(28*t)%29 = 1 := by
    rw [pow_mul,Nat.pow_mod,show (2:ℕ)^28%29=1 by decide,one_pow]
    decide
  rw [spacing,Nat.mul_mod,h,two]

theorem select_mod (h : A%29 = 1) (N : ℕ) : selectN A N % 29 = 18 := by
  rw [selectN,Nat.mul_mod,h]
  omega

theorem select_bounds (p : 0 < A) (N : ℕ) :
    3*N < 2*selectN A N ∧ 2*selectN A N ≤ 3*N + 94*A := by
  have id : 2*selectN A N = 58*A*(3*N/(58*A))+94*A := by
    unfold selectN
    ring
  have up := Nat.mul_div_le (3*N) (58*A)
  have dn := Nat.lt_mul_div_succ (3*N) (by omega : 0 < 58*A)
  rw [Nat.mul_succ] at dn
  omega

theorem mass_lower (p : 0 < t) (e : s = 135488*t) : 2^(657000*t) ≤ mass s := by
  exact (base29 p e).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem mass_upper (p : 0 < t) (e : s = 135488*t) : 2*mass s ≤ 2^(700000*t) := by
  calc
    _ ≤ 2*(2^5)^(s+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ ≤ _ := by rw [← pow_mul,← pow_succ']; exact n_two_le (by omega)

theorem mass_margin (p : 0 < t) (e : s = 135488*t) (size : Z ≤ 2^133000) :
    1000*spacing t Z < mass s := by
  apply lt_of_lt_of_le _ (mass_lower p e)
  unfold spacing
  refine lt_of_le_of_lt (Nat.mul_le_mul (by decide : 1000 ≤ 2^10)
    (Nat.mul_le_mul_right _ size)) ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem select_zone (p : 0 < A) (e : 1000*A < N) :
    3*N < 2*selectN A N ∧ 3*selectN A N < 5*N ∧
    29*A + 29 ≤ selectN A N ∧ 4*N + 3*(29*A) ≤ 3*selectN A N := by
  obtain ⟨le,hi⟩ := select_bounds p N
  omega

theorem select_setup (a : Base L) (p : 0 < t) (ht : 8 ∣ t) (e : s = 135488*t)
    (ke : k = 28*s+4) (z : Z = enlarge L) (ne : n = selectN (spacing t Z) (mass s)) :
    Setup t s k L Z n := by
  subst Z
  have pos := Nat.mul_pos a.nonzero (by positivity : 0 < 2^(28*t))
  obtain ⟨le,hi,_⟩ := select_zone pos (mass_margin p e a.generous)
  refine ⟨p,ht,e,ke,a.pos,a.size.trans (n_two_le (Nat.le_mul_of_pos_right _ p)),
    a.cop,a.periods,Base.divides _,Base.all_steps _,?_,?_⟩
  · rw [ne]
    apply (mass_lower p e).trans
    unfold spacing at *
    omega
  · rw [ne]
    apply le_trans _ (mass_upper p e)
    unfold spacing at *
    omega

end

end Symmetry
