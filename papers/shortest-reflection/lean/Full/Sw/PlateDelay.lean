import Sw.Plate24

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 200000

variable {v : Tag} {p i j d k n r a b c m t W M D R : ℕ} {s : Frame}
variable {F A G S Z : ℤ[X]} {u y : ℤ} {B : List ℤ}

theorem power_multiple (d k : ℕ) : phi d ∣ X^(d*k)-1 := by
  rw [pow_mul]
  have z := (cyclotomic.dvd_X_pow_sub_one d ℤ).trans (sub_dvd_pow_sub_pow _ _ k)
  rwa [one_pow] at z

theorem at_one (B : List ℤ) (d k : ℕ) : phi d ∣ stencil B (X^(d*k))-C B.sum := by
  induction B with
  | nil => simp [stencil]
  | cons x xs ih =>
    rw [stencil,List.sum_cons,map_add,add_sub_add_left_eq_sub]
    convert dvd_add (dvd_mul_of_dvd_left (power_multiple d k) (stencil xs (X^(d*k)))) ih using 1
    ring

theorem plate_delay (hv : v ∈ s.tests) (z : Pulse s v r W M F)
    (eq : s.count v = 8+1)
    (hit : factor v ^ s.count v ∣ C (p:ℤ)*G - (X^(idx v)-1)^8*F) (k : ℕ) :
    factor v ^ s.count v ∣ stencil plate (X^(idx v*k))*z.Z -
      C ((k:ℤ)^8*z.cost*p*8631546)*G := by
  have item := z.delay hv eq hit k
  have h := at_one quotient (idx v) k
  rw [plate_data.2] at h
  have a := mul_dvd_mul (pow_dvd_pow_of_dvd (power_multiple (idx v) k) 8) h
  rw [←pow_succ,←eq] at a
  rw [factor_plate]
  change phi (idx v)^s.count v ∣ _
  rw [map_mul _ _ (8631546:ℤ)]
  convert dvd_add (dvd_mul_of_dvd_left a z.Z)
    (dvd_mul_of_dvd_right item (C (8631546:ℤ))) using 1
  ring

end Refinement

end
end Shortest.Frequency
