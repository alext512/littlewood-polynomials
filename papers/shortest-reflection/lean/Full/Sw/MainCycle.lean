import Sw.Uniform

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

def lead : ℤ[X] := C ((frame31.P:ℤ)^1151147)*poly frame31.Q mainList

theorem arity31 : frame31.Q.totient = 893730 :=
  Nat.totient_prime_pow frame31.pr (Nat.succ_pos frame31.m)

theorem leading_cost (r : ℕ) (u : r ≤ 1028812403774) :
    frame31.need r ≤ 1151147*frame31.Q.totient+(frame31.P^frame31.m*14+29790) := by
  have ee := congrArg (fun y : ℕ => 1151147*y+(frame31.P^frame31.m*14+29790)) arity31
  exact le_trans (need31 r).le ((Nat.add_le_add_right u 2651400).trans ee.ge)

open Sieve

theorem admitted_of_parity {r n : ℕ} (u : r ≤ 1028812403774)
    (ok : Allowed frame31 n r) (res : n%1847042 = 29791*42) :
    Admitted frame31 n r lead := by
  have b : Input frame31.P (frame31.P^frame31.m) 14 29790 mainList :=
    main_input (by decide)
  have c : ∀ i < frame31.Q, mainList i%2 = (Rays.size n frame31.Q i:ℤ)%2 :=
    main_parity res
  exact Input.admit (s:=frame31) (a:=1151147) b
    (by decide) (by decide) (by decide) c (leading_cost _ u) ok

theorem triple_position {B : ℕ} (u : Window B) : (3*B)%1847042 = 29791*42 := by
  have := u.position
  omega

theorem main_admitted {r : ℕ} (p : 0 < r) (u : r ≤ 1028812403774) :
    Admitted frame31 (3*large) r lead :=
  admitted_of_parity u (allow31 p (u.trans (by decide)) (dvd_mul_left large 3)
    (Nat.mul_pos (by decide) large_window.positive)) (triple_position large_window)

theorem main_cycle {r : ℕ} (p : 0 < r) (u : r ≤ 1028812403774) :
    ∃ A, frame31.beginning r ∣ A ∧ A.natDegree < 3*large ∧ Parity (3*large) A ∧
      X^frame31.Q-1 ∣ lead-A := (main_admitted p u).odd

end
end Shortest.Frequency
