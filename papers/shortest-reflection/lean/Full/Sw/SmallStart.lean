import Sw.SmallOpen

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
structure Prepared (n : ℕ) (F : ℤ[X]) : Prop where
  left : Opened frame3 n H main F
  paired : Paired n H F
  good : ∃ U, F = P*U ∧ ∀ i < l, Good U i

theorem strip_anti (e : P*F = -reflect (n-1) (P*F))
    (h : (P*F).natDegree < n) :
    F = -reflect (n-1-2*m) F := by
  rw [Pmirror (Nat.le_sub_one_of_lt h)] at e
  exact mul_left_cancel₀ Pne e

theorem shift_guard (e : Opened frame3 n H main (P*F)) (sym : P*F = -reflect (n-1) (P*F))
    (fit : 2^40 ≤ n) (len : G.natDegree < 1458) (good : ∀ i < l,
      Good (add_pair (n-1-2*m) F (mods G)) i) :
    Prepared n (add_pair (n-1) (P*F) (P*mods G)) := by
  have b := mod_fit fit len
  have t : C 2 ∣ P*mods G := by rw [Pstep]; exact dvd_mul_right _ _
  have g : frame3.guard H ∣ P*mods G := by
    rw [Pstep]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨w,z⟩ := Open_pair e sym t g b
  refine ⟨w,?_,_,?_,good⟩
  · rw [Paired,flipAt,show (-1:ℤ)^H = -1 from (by decide : Odd H).neg_one_pow,
      map_neg,map_one,neg_mul,one_mul,←z,sub_self]
    exact dvd_zero _
  rw [add_pair,add_pair,Pmirror (Nat.le_sub_one_of_lt b),mul_add,mul_add]

theorem prepare (fit : 2^40 ≤ n) (dv : m ∣ n) (e : Opened frame3 n H main A)
    (sym : A = flipAt (n-1) H A) : ∃ Z, Prepared n Z := by
  obtain ⟨T,eq⟩ := e.start
  rw [split_main,mul_assoc] at eq
  change A=P*(R*T) at eq
  subst A
  rw [flipAt,show (-1:ℤ)^H= -1 from (by decide : Odd H).neg_one_pow,
    map_neg,map_one,neg_mul,one_mul] at sym
  have ne : m ∣ n-1-2*m+1 := by unfold m at *; omega
  have w : m ≤ n-1-2*m+1 := by unfold m at *; omega
  obtain ⟨G,len,h⟩ := adjust (dvd_mul_right R T) (Pbound (Nat.le_sub_one_of_lt e.len)) ne w
    (strip_anti sym e.len) (fun _ x => Pbound (Nat.le_sub_one_of_lt (mod_fit fit x)))
  exact ⟨_,shift_guard e sym fit len h⟩

theorem beginning : ∃ Z, Prepared small Z := by
  obtain ⟨A,u,v⟩ := (admitted (by decide : 0 < H) le_rfl).symmetric (flipped enough classes)
  have dv : m ∣ small := by
    have e := classes
    unfold m
    omega
  exact prepare (large_enough (by decide)) dv u v

end Little

end
end Shortest.Frequency
