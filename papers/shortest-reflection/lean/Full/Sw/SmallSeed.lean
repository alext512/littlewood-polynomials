import Sw.Uniform
import Sw.FlipSlot

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

abbrev H : ℕ := 168781723
abbrev m : ℕ := 2187
abbrev l : ℕ := 729
abbrev q : ℕ := 6561
def D : ℕ := 3^38593
def trio (i : ℕ) : ℤ := if i=0 then 1 else if i=1 then -1 else 0
def marks := tiles 2187 trio
def main : ℤ[X] := C (D:ℤ)*poly q marks

theorem classes : small % 13122 = 4374 := by
  rw [← Nat.mod_mod_of_dvd small (by decide : 13122 ∣ modulus),smallProof.2.2]
  decide

theorem size : 2^61181 ≤ small := small_binary.1.le

theorem large_enough {k : ℕ} (u : k ≤ 61181) : 2^k ≤ small :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) u).trans size

theorem enough : q ≤ small := (by decide : q ≤ 2^13).trans (large_enough (by decide))
theorem positive : 0 < small := lt_of_lt_of_le (by decide : 0 < q) enough

theorem marks_input : Input 3 2187 1 2186 marks := by
  apply uniform_input (by decide) (a:=6) rfl (by decide)
  · norm_num [sum_range_succ,trio]
  intro t ht
  rw [show t=0 by omega]
  norm_num [sum_range_succ,trio]

theorem par {n : ℕ} (eq : n % 13122 = 4374) :
    ∀ i < q, marks i%2 = (Rays.size n q i:ℤ)%2 := by
  intro i hi
  unfold marks tiles trio Rays.size q at *
  split_ifs <;> omega

theorem arity : frame3.Q.totient = 4374 :=
  Nat.totient_prime_pow frame3.pr (Nat.succ_pos frame3.m)

theorem admitted {r : ℕ} (hr : 0 < r) (cap : r ≤ H) :
    Admitted frame3 small r main := by
  have t := Input.admit (s:=frame3) (a:=38593) (h:=1) (ρ:=2186) (z:=marks)
    marks_input (by decide) (by decide) (by decide) (par classes)
    (by rw [need3,arity]; unfold H at cap; exact Nat.add_le_add_right cap 28432)
    (allow3 hr (cap.trans (by decide)) (dvd_refl _) positive)
  rw [main,D,Nat.cast_pow]
  exact t

theorem flipped {n : ℕ} (b : q ≤ n) (eq : n % 13122 = 4374) :
    SymCycle n H frame3.Q main := by
  apply tiles_flip marks _ (by decide) b
  intro i hi
  rw [show (-1:ℤ)^H = -1 from (by decide : Odd H).neg_one_pow]
  unfold marks tiles trio q at *
  split_ifs <;> omega

end Little

end
end Shortest.Frequency
