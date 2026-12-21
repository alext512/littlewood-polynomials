import Sw.SmallMove
import Sw.Paired

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {S : ℤ[X]}

theorem Open_add (p : Opened s n r S F) (e : C 2 ∣ G) (f : s.guard r ∣ G)
    (len : G.natDegree < n) :
    Opened s n r S (F+G) := by
  refine ⟨dvd_add p.start ((dvd_mul_right _ (phi s.Q)).trans f),?_,
    (natDegree_add_le ..).trans_lt (max_lt p.len len),?_⟩
  · rw [Parity,add_sub_right_comm]
    exact dvd_add p.odd e
  rw [←sub_sub]
  exact dvd_sub p.endHit ((dvd_mul_left _ (s.beginning r)).trans f)

theorem Open_pair (p : Opened s n r S F) (sym : F = -reflect (n-1) F)
    (e : C 2 ∣ G) (f : s.guard r ∣ G) (len : G.natDegree < n) :
    Opened s n r S (add_pair (n-1) F G) ∧
    add_pair (n-1) F G = -reflect (n-1) (add_pair (n-1) F G) := by
  have a : C 2 ∣ -reflect (n-1) G := by
    obtain ⟨T,eq⟩ := e
    rw [eq,reflect_C_mul,dvd_neg]
    exact dvd_mul_right _ _
  have g : s.guard r ∣ -reflect (n-1) G := by
    rw [dvd_neg]
    exact mirror_div f (Nat.le_sub_one_of_lt len) (s.guard_monic r).ne_zero
      (by rw [s.guard_flip]; exact dvd_mul_left ..)
  have w : (-reflect (n-1) G).natDegree < n := by
    rw [natDegree_neg]
    exact (mirror_len (Nat.le_sub_one_of_lt len)).trans_lt (by omega)
  refine ⟨Open_add (Open_add p e f len) a g w,?_⟩
  rw [add_pair,reflect_add,reflect_add,reflect_neg,mirror_twice,neg_add,neg_add,neg_neg,←sym]
  abel

def P : ℤ[X] := (X^m-1)^2

theorem Pne : P ≠ 0 := pow_ne_zero _ (cycle_ne (by decide : 0 < m))

theorem Plen : P.natDegree=2*m := by
  rw [P,natDegree_pow]
  exact congrArg (2*·) (show ((X:ℤ[X])^m-1).natDegree=m by
    simpa using natDegree_X_pow_sub_C (n:=m) (r:=(1:ℤ)))

theorem Pbound (h : (P*F).natDegree ≤ n) : F.natDegree ≤ n-2*m := by
  by_cases z : F=0
  · simp [z]
  rw [natDegree_mul Pne z,Plen] at h
  omega

theorem Pmirror (h : (P*F).natDegree ≤ n) :
    -reflect n (P*F) = P*(-reflect (n-2*m) F) := by
  rw [mirror_product h Pne,Plen]
  have z : P.reverse = P := by rw [P,flip_pow,flip_power,neg_sq]
  rw [z,mul_neg]

theorem Pstep (G : ℤ[X]) : P*mods G = C 2 * (frame3.guard H * G) := by
  have eq : frame3.guard H = P * RH := by
    rw [Frame.guard,split_main,mul_assoc]
    rfl
  rw [mods,eq,mul_left_comm P,mul_assoc P]

theorem guard_len (s : Frame) (r : ℕ) :
    (s.guard r).natDegree ≤ r+2*s.U^2 := by
  have d : s.guard r ∣ s.complete r := by
    rw [←s.full_id r,Frame.guard]
    exact mul_dvd_mul_left _ (dvd_prod_of_mem factor s.end_free)
  exact (natDegree_le_of_dvd d (s.complete_monic r).ne_zero).trans (s.degree r)

theorem mod_fit (wide : 2^40 ≤ n) (len : G.natDegree < 1458) :
    (P*mods G).natDegree < n := by
  rw [Pstep]
  have w := guard_len frame3 H
  have g : H+2*frame3.U^2 + 1458 ≤ 2^40 := by decide +kernel
  apply natDegree_mul_le.trans_lt
  rw [natDegree_C,zero_add]
  exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_of_le_of_lt w len).trans_le (g.trans wide))

end Little

end
end Shortest.Frequency
