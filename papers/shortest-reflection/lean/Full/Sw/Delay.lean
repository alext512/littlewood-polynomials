import Sw.Pulse

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Rays

variable {d m p i j b t a k n r u e W M : ℕ} {F G H : ℤ[X]} {v w : Tag} {s : Frame}

theorem geo_at (hd : 0 < d) (k : ℕ) :
    phi d ∣ layer k d - C (k:ℤ) := by
  refine (cyclotomic.dvd_X_pow_sub_one d ℤ).trans ((cycle_iff hd).mpr ?_)
  intro i _
  have g := layer_on_cycle (dvd_refl d) i k (1:ℤ[X])
  have h := scalar_slot d i (k:ℤ) 1
  rw [mul_one] at g h
  rw [map_sub,g,h,sub_self]

theorem delayed (hd : 0 < d) (u : phi d ∣ G - C (a:ℤ)*F)
    (b k : ℕ) : phi d^(b+1) ∣
    (X^(d*k)-1)^b*G - C ((k:ℤ)^b*a)*(X^d-1)^b*F := by
  have t := (geo_at hd k).trans (sub_dvd_pow_sub_pow _ _ b)
  have h := dvd_add (dvd_mul_of_dvd_left t G) (dvd_mul_of_dvd_right u (C (k:ℤ)^b))
  have g := mul_dvd_mul (pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one d ℤ) b) h
  rw [pow_succ,Nat.mul_comm d k,←layer_identity k d,mul_pow,map_mul,map_pow]
  convert g using 1
  ring

theorem Pulse.delay (hv : v ∈ s.tests) (z : Pulse s v r W M F)
    (eq : s.count v = b+1)
    (hit : factor v ^ s.count v ∣ C (p:ℤ)*G - (X^(idx v)-1)^b*F) (k : ℕ) :
    factor v ^ s.count v ∣ (X^(idx v*k)-1)^b*z.Z - C ((k:ℤ)^b*z.cost*p)*G := by
  have h := delayed (a:=z.cost.toNat) (idx_pos hv)
    (G:=z.Z) (F:=F) (by rw [Int.toNat_of_nonneg z.positive.le]; exact z.target) b k
  rw [Int.toNat_of_nonneg z.positive.le,←eq] at h
  have q := dvd_sub h (dvd_mul_of_dvd_right hit (C ((k:ℤ)^b*z.cost)))
  rw [map_mul _ _ (p:ℤ)]
  convert q using 1
  ring

theorem Pulse.limit (z : Pulse s v r W M F) (w : 0 < W) (k b i : ℕ) :
    (W:ℤ)*|((X^(idx v*k)-1)^b*z.Z).coeff i| ≤ z.cost*(idx v)*2^b*M := by
  let R := C (W:ℤ)*z.Z
  have g : Peak R (z.cost*(idx v)*M) := by
    intro j
    rw [show R = C (W:ℤ)*z.Z from rfl,coeff_C_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (W:ℤ))]
    exact z.flat j
  have u := z.positive
  have h := g.diff (by positivity) (idx v*k) b i
  rw [show R = C (W:ℤ)*z.Z from rfl,mul_left_comm,coeff_C_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (W:ℤ))] at h
  exact h.trans (le_of_eq (by ring))

theorem Pulse.width (z : Pulse s v r W M F) (k b : ℕ)
    (sz : b*(idx v*k)+(s.padding r + W) ≤ n) :
    ((X^(idx v*k)-1)^b*z.Z).natDegree < n := by
  refine natDegree_mul_le.trans_lt (lt_of_lt_of_le ?_ sz)
  rw [natDegree_pow]
  have e := natDegree_sub_le ((X:ℤ[X])^(idx v*k)) 1
  rw [natDegree_X_pow,natDegree_one,max_eq_left (Nat.zero_le _)] at e
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left b e) z.len

end
end Shortest.Frequency
