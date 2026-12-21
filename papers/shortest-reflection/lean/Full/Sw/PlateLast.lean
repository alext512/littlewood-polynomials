import Sw.PlateHigh

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 600000

variable {v : Tag} {p i j d k n r a b c m t W M R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

open Little
variable {fee : ℕ}

open Rays
variable {x : Word}

theorem late_primary (h : Rounded small F) :
    Nonempty (SiteTerm frame3 frame3.endTag (H+1) small denom primary_fee F) := by
  have p := setup.2.1
  refine ⟨⟨_,_,mass_pos p,(wave_width (D:ℤ) principal p).trans_le setup.2.2.2.1,
    principal_bound,(main_high box).mult _,?_⟩⟩
  rw [frame3.end_count,pow_one]
  have e : phi q ∣ main - F := h.left.endHit
  have t := dvd_add (read_top box) (dvd_mul_of_dvd_right e (C (mass box)))
  rw [mul_sub,sub_add_sub_cancel] at t
  exact t

theorem late_jet (h : Rounded small F) :
    Nonempty (SiteTerm frame3 jetTag (H+1) small denom jet_fee F) := by
  obtain ⟨U,eq,u⟩ := h.jet
  obtain ⟨y,z⟩ := make_stripe u
  have w := (wave_width C₀ (share y) setup.2.2.1).trans_le setup.2.2.2.2.1
  have b := delayed_twice w
    (g:=fun i => C₀*((cold i:ℤ)*18)*(q*pads.eval 1))
    (fun i => by dsimp only; rw [cold_eq distance_div]) (height z window)
  refine ⟨⟨_,_,jet_pos,b.1.trans_le setup.2.2.2.2.2,?_,pulse_high z distance_div _,?_⟩⟩
  · intro j
    exact jet_arithmetic pads_data.1.1 (b.2 j)
  rw [show jetTag=tag frame3.P 6 by rfl,quad_count]
  have t := dvd_sub (pulse_target (read_share z window) distance) (dvd_mul_of_dvd_right eq (C jetCost))
  change phi Little.m^3 ∣ pulse (Little.m*distance) _ - C jetCost*(P*U) - C jetCost*(F-P*U) at t
  rw [mul_sub,sub_sub_sub_cancel_right] at t
  exact t

end Refinement

end
end Shortest.Frequency
