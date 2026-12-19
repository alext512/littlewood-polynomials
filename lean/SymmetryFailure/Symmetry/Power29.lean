import Symmetry.Period
import Obstruction.Cyclic

namespace Symmetry
open Finset

open Polynomial
noncomputable section

/-! The 29th difference at stride L is the difference at stride 29L
plus 29 times the first difference composed with an integer operator. -/

variable {L r s k : ℕ} {u : Seq ℤ} {m : ℤ}

def Multiple (m : ℤ) (u : Seq ℤ) : Prop := ∀ j, m ∣ u j

theorem Multiple.op (h : Multiple m u) (P : ℤ[X]) : Multiple m (act P u) := by
  intro i
  rw [act_range _ _ _ (Nat.lt_succ_self _)]
  exact dvd_sum fun j _ => dvd_mul_of_dvd_right (h (i+j)) _

theorem Multiple.sum {v : Seq ℤ} (h : Multiple m u) (g : Multiple m v) :
    Multiple m (u+v) := fun j => dvd_add (h j) (g j)

theorem Multiple.factor {A P : ℤ[X]} (h : Multiple m (act P u)) (d : P ∣ A) :
    Multiple m (act A u) := by
  obtain ⟨B,rfl⟩ := d
  rw [mul_comm,act_mul]
  exact h.op _

theorem difference29 (L : ℕ) : ∃ Q : ℤ[X],
    delta L ^ 29 = delta (29*L) + C 29 * (delta L * Q) := by
  obtain ⟨Q,h⟩ := Obstruction.first_step (by decide : Nat.Prime 29)
  refine ⟨compRingHom (X^L) Q,?_⟩
  have E := congrArg (compRingHom (X^L)) h
  simp only [Obstruction.D,Obstruction.period,map_pow,map_add,map_mul,map_sub,map_one,
    show compRingHom (X^L) (X:ℤ[X]) = X^L by simp,
    show compRingHom (X^L) (C ((29:ℕ):ℤ)) = C 29 by simp] at E
  simpa only [delta,Nat.mul_comm 29 L, pow_mul] using E

theorem difference_step {L t : ℕ} (u : Seq ℤ) :
    ∃ Q : ℤ[X], act (delta L ^ (28+(t+1))) u =
      act (delta L ^ t) (act (delta (29*L)) u) +
      act (C 29) (act Q (act (delta L ^ (t+1)) u)) := by
  obtain ⟨Q,h⟩ := difference29 L
  refine ⟨Q,?_⟩
  have e : delta L ^ (28+(t+1)) = delta L ^ t * delta (29*L) +
      C 29 * (Q * delta L ^ (t+1)) := by
    rw [show 28+(t+1)=t+29 by omega,pow_add,h,pow_succ]
    ring
  rw [e,act_add,act_mul,act_mul (C 29),act_mul Q]

theorem power_multiple (s r : ℕ) (h : act (delta (29*L)^r) u = 0) :
    Multiple ((29:ℤ)^(s+1-r)) (act (delta L ^ (28*s+r)) u) := by
  induction s generalizing r u with
  | zero =>
    cases r with
    | zero =>
      rw [pow_zero,act_one] at h
      rw [h,act_nil]
      exact fun _ => dvd_zero _
    | succ r =>
      rw [show 0+1-(r+1)=0 by omega,pow_zero]
      exact fun _ => one_dvd _
  | succ s ih =>
    cases r with
    | zero =>
      rw [pow_zero,act_one] at h
      rw [h,act_nil]
      exact fun _ => dvd_zero _
    | succ r =>
      rw [show 28*(s+1)+(r+1)=28+(28*s+r+1) by omega]
      obtain ⟨Q,e⟩ := difference_step (L := L) (t := 28*s+r) u
      rw [e]
      apply Multiple.sum
      · rw [pow_succ,act_mul] at h
        rw [show s+1+1-(r+1)=s+1-r by omega]
        exact ih r h
      · have d := (ih (r+1) h).op Q
        rw [show 28*s+r+1=28*s+(r+1) by omega]
        intro j
        rw [act_C,Int.cast_id]
        refine dvd_trans (pow_dvd_pow (29:ℤ)
          (show s+1+1-(r+1) ≤ 1 + (s+1-(r+1)) by omega)) ?_
        rw [pow_add,pow_one]
        exact mul_dvd_mul dvd_rfl (d j)

theorem E_multiple {E : ℤ[X]} (h : act (delta (29*L)^7) u = 0)
    (d : delta L ^ (28*s+4) ∣ E) :
    Multiple ((29:ℤ)^(s-7)) (act E u) := by
  have f := power_multiple (s-1) 7 h
  rw [show s-1+1-7=s-7 by omega] at f
  by_cases a : s = 0
  · rw [a,Nat.zero_sub,pow_zero]; exact fun _ => one_dvd _
  exact f.factor (dvd_trans (pow_dvd_pow _ (by omega : 28*(s-1)+7 ≤ 28*s+4)) d)

end

end Symmetry
