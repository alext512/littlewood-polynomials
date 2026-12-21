import Sw.Ledger
import Sw.MainCycle

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m : ℕ} {s : Frame}

theorem scaled_represent (s : Frame) (z : Word) (u : ℕ)
    (g : ∀ j < s.P^s.m, ∑ i ∈ range s.P, z (s.P^s.m*i+j) = 0)
    (bnd : ∀ i < s.Q, |z i| ≤ (b:ℤ)) :
    Represent s.endTag (C ((s.P:ℤ)^u) * poly s.Q z) (b*s.P^u) := by
  rw [cycle_scale]
  apply Represent.plain _ s.pr.pos
  · intro j hj
    rw [←mul_sum]
    exact mul_eq_zero_of_right _ (g j hj)
  · intro i hi
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s.P:ℤ)^u),
      Nat.cast_mul,Nat.cast_pow,mul_comm (b:ℤ)]
    exact mul_le_mul_of_nonneg_left (bnd _ hi) (by positivity)

theorem lead_rep : Represent frame31.endTag lead (4*scale31) :=
  scaled_represent frame31 mainList 1151147 (main_input (ρ:=0) (by decide)).balance
    (fun i _ => main_bound i)

theorem cost_four {n e : ℕ} (h : 134980*(923521*e) < 100000*n) :
    10000*923521*(4*e) ≤ 9986*(3*n) := by omega

theorem critical_balance (p : 0 < r) (u : r ≤ 1028812403774) :
    Nonempty (Matched frame31 r (3*large) denom maxFee lead) := by
  have t := cost_four large_size.1
  have z : large ≤ 3*large := Nat.le_mul_of_pos_left _ (by decide)
  have f : Invoice frame31 r (3*large) denom maxFee (4*scale31) fee31 :=
    invoice31 (β:=2) z (Or.inr ⟨le_trans u (by decide),rfl⟩) t t
  exact f.matching lead_rep (main_admitted p u)

end
end Shortest.Frequency
