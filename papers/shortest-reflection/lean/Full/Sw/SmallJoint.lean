import Sw.SmallCosts

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Little
open Sieve
set_option exponentiation.threshold 200000

variable {v w : Tag} {n i j r d k b t : ℕ} {F G A B Y : ℤ[X]} {a c : ℤ}

open Rays
variable {f g x y : Word} {z : ℤ}
variable {s : Frame} {W L K : ℕ}
theorem principal_bound (i : ℕ) :
    (denom:ℤ)*|(C (D:ℤ)*tint principal (wave box)).coeff i| ≤
      mass box * (primary_fee i:ℤ) := by
  rw [coeff_C_mul,tint_coeff,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have t := primary_max i
  by_cases a : free i
  · rw [if_pos a,abs_nonpos_iff] at t
    rw [t,abs_zero,zero_mul,mul_zero,mul_zero,primary_fee,if_pos a,Nat.cast_zero,mul_zero]
  rw [primary_fee,if_neg a]
  rw [if_neg a] at t
  have b := principal_arithmetic (u:=pads.eval 1)
    (z:=(D:ℤ)*(principal i * (wave box).coeff i)) pads_data.1.1
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at b
  apply b
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right t (abs_nonneg _)).trans
    (by rw [one_mul]; exact wave_peak _ _)) (Nat.cast_nonneg _)

theorem principal_term (h : Rounded small F) :
    Nonempty (SiteTerm frame3 frame3.endTag H small denom primary_fee F) := by
  have p := setup.2.1
  refine ⟨⟨_,_,mass_pos p,(wave_width (D:ℤ) principal p).trans_le setup.2.2.2.1,
    principal_bound,(primary_alone box).mult _,?_⟩⟩
  rw [frame3.end_count,pow_one]
  have e : phi q ∣ main - F := h.left.endHit
  have t := dvd_add (read_top box) (dvd_mul_of_dvd_right e (C (mass box)))
  rw [mul_sub,sub_add_sub_cancel] at t
  exact t

def jetCost := 2*(distance:ℤ)^2*(45*mass window)

theorem jet_pos : 0 < jetCost := by
  have p := mass_pos setup.2.2.1
  have t := setup.1
  exact mul_pos (mul_pos (by decide)
    (pow_pos (show (0:ℤ) < distance by exact_mod_cast t) _)) (mul_pos (by decide) p)

theorem jet_term (h : Rounded small F) :
    Nonempty (SiteTerm frame3 jetTag H small denom jet_fee F) := by
  obtain ⟨U,eq,u⟩ := h.jet
  obtain ⟨y,z⟩ := make_stripe u
  have w := (wave_width C₀ (share y) setup.2.2.1).trans_le setup.2.2.2.2.1
  have b := delayed_twice w
    (g:=fun i => C₀*((cold i:ℤ)*18)*(q*pads.eval 1))
    (fun i => by dsimp only; rw [cold_eq distance_div]) (height z window)
  refine ⟨⟨_,_,jet_pos,b.1.trans_le setup.2.2.2.2.2,?_,pulse_alone z distance_div _,?_⟩⟩
  · intro j
    exact jet_arithmetic pads_data.1.1 (b.2 j)
  rw [show jetTag=tag frame3.P 6 by rfl,quad_count]
  have t := dvd_sub (pulse_target (read_share z window) distance) (dvd_mul_of_dvd_right eq (C jetCost))
  change phi m^3 ∣ pulse (m*distance) _ - C jetCost*(P*U) - C jetCost*(F-P*U) at t
  rw [mul_sub,sub_sub_sub_cancel_right] at t
  exact t

end Little

end
end Shortest.Frequency
