import Sw.PlateRest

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

theorem above_one (hi : i ≤ s.m) (w : Wraps (s.P^(i+1)) x) (z : ZeroSum s.P (s.P^i) x)
    (d : s.pad H (tag s.P i) ∣ G) :
    Alone s (tag s.P i) (H+1) (tint x G) := by
  refine ⟨?_,(alone_at hi w z d).others⟩
  have p : 0 < s.U := pow_pos (by decide : 0 < 2) _
  have dv : layer s.P (s.P^i)^(H+1) ∣ G :=
    dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : H+1 ≤ H+2*s.U)) _) d
  simpa only [phi,cyclotomic_one] using z.killed (one_dvd _) dv

theorem main_high (W : ℕ) : Alone frame3 frame3.endTag (H+1) (tint principal (wave W)) :=
  above_one (le_refl frame3.m) primary_per primary_sum (wave_main W)

theorem bias_high (W : ℕ) (h : Wraps Little.m x) :
    Alone frame3 frame3.endTag (H+1) (tint (bias x) (wave W)) :=
  above_one (le_refl frame3.m) (bias_per h) (bias_sum h) (wave_main W)

theorem stripe_high (W : ℕ) (h : Bounded F x) :
    Alone frame3 jetTag (H+1) (tint x (wave W)) :=
  above_one (by decide : 6 ≤ frame3.m) h.period h.balance (wave_jet W)

theorem pulse_high (u : Bounded F x) (dv : q ∣ b) (W : ℕ) :
    Alone frame3 jetTag (H+1) (pulse b (C C₀*tint (share x) (wave W))) := by
  rw [share_eq,mul_add,show ∀ Z T : ℤ[X], pulse b (Z+T)=pulse b Z+pulse b T by
    intro Z T; simp only [pulse,mul_add]]
  exact (((((stripe_high W u).mult (C 5)).mult (C C₀)).mult
    (X^b-1)).mult (X^(2*b)-1)).add (((bias_high W u.period).mult (C C₀)).slide dv _)


end Refinement

end
end Shortest.Frequency
