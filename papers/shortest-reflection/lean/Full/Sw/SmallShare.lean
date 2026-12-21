import Sw.SmallPad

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
theorem split_q : layer q 1 = layer m 1*layer 3 m := by
  apply mul_left_cancel₀ (show (X-1:ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1:ℤ))
  rw [←mul_assoc, layer_line, layer_line,layer_identity]
  rfl

theorem read_top (W : ℕ) :
    phi q ∣ C (D:ℤ)*tint principal (wave W) - C (mass W)*main := by
  have t := (cyclotomic.dvd_X_pow_sub_one q ℤ).trans
    (primary_per.read (by decide : 0 < q) (pads*layer W 1))
  rw [eval_mul,layer_eval,principal_reads] at t
  rw [main,mul_left_comm (C (mass W)),←mul_sub]
  exact dvd_mul_of_dvd_right t _

theorem read_stripe (u : Bounded F y) (W : ℕ) :
    phi m ∣ tint y (wave W) - C (3*mass W)*poly m y := by
  have t := (cyclotomic.dvd_X_pow_sub_one m ℤ).trans
    (u.period.read (by decide : 0 < m) (layer 3 m*(pads*layer W 1)))
  rw [eval_mul,eval_mul,layer_eval,layer_eval,Nat.cast_ofNat] at t
  rw [wave,split_q,mul_assoc]
  exact t

theorem read_bias (u : Bounded F y) (W : ℕ) :
    phi m ∣ tint (bias y) (wave W) := by
  have d : layer 3 m ∣ wave W := by
    rw [wave,split_q]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (cyclotomic.dvd_X_pow_sub_one m ℤ).trans
    (by simpa only [pow_one] using (bias_sum u.period).divides (a:=1) (F:=wave W) (by rwa [pow_one]))

theorem chain_jet {p : ℤ[X]} {a c : ℤ} {Z T E : ℤ[X]}
    (d : p ∣ Z - C (3*a)*T) (e : p ∣ C c*T - C 3*F) (w : p ∣ E) :
    p ∣ C c*(C 5*Z + E) - C (45*a)*F := by
  have v := dvd_add (dvd_add (dvd_mul_of_dvd_right d (C c*C 5))
    (dvd_mul_of_dvd_right e (C 5*C (3*a)))) (dvd_mul_of_dvd_right w (C c))
  rw [show (45:ℤ)*a=5*(3*a)*3 by ring,map_mul,map_mul C 5]
  convert v using 1
  ring

theorem read_share (u : Bounded F y) (W : ℕ) :
    phi m ∣ C C₀*tint (share y) (wave W) - C (45*mass W)*F := by
  rw [share_eq]
  exact chain_jet (read_stripe u W) u.target (read_bias u W)

theorem read_product (p f g x y : ℤ[X]) (h : p ∣ f-x) (w : p ∣ g-y) : p ∣ f*g-x*y := by
  have t := dvd_add (dvd_mul_of_dvd_left h g) (dvd_mul_of_dvd_right w x)
  rwa [sub_mul,mul_sub,sub_add_sub_cancel] at t

def pulse (b : ℕ) (Z : ℤ[X]) := (X^(2*b)-1)*((X^b-1)*Z)

theorem pulse_target {a : ℤ} (h : phi m ∣ G - C a*F) (k : ℕ) :
    phi m^3 ∣ pulse (m*k) G - C (2*(k:ℤ)^2*a)*(P*F) := by
  have t := read_product _ _ _ _ _ (geo_at (by decide : 0 < m) (2*k))
    (read_product _ _ _ _ _ (geo_at (by decide : 0 < m) k) h)
  have p := mul_dvd_mul (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one m ℤ) 2) t
  rw [pow_succ (phi m) 2]
  rw [pulse,show 2*(m*k)=2*k*m by ring, Nat.mul_comm m k,
    ←layer_identity (2*k),←layer_identity k]
  convert p using 1
  rw [P,Nat.cast_mul,Nat.cast_ofNat,map_mul,map_mul,map_pow,map_mul]
  ring

end Little

end
end Shortest.Frequency
