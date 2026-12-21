import Sw.Tune

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n k G r D R a b p j d : ℕ} {A S F P T : ℤ[X]}

variable {Z : ℤ[X]} {c t : ℤ}

def adjust (s : Frame) (r d : ℕ) (Z T : ℤ[X]) (c t : ℤ) :=
  C ((d:ℤ)^r)*Z + C (4*t*c-T.eval 1)*((X^d-1)^r*s.cycle)

theorem adjust_cost (d : ℕ) (t : ℤ) (e : Z - C c*A = s.complete r*T) :
    s.complete (r+1) ∣ adjust s r d Z T c t - C (c*(d:ℤ)^r)*vary s r A t := by
  let L := C ((d:ℤ)^r)*T+C (4*t*c-T.eval 1)*(layer d 1)^r-C (c*(d:ℤ)^r)*C (4*t)
  have f : (X-1) ∣ L := by
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot.def,L,eval_sub,eval_add,eval_mul,eval_pow,eval_C,layer_eval]
    ring
  have g : (X:ℤ[X])^d-1 = (X-1)*layer d 1 := (layer_line d).symm
  have z : s.complete (r+1) = s.complete r * (X-1) := by
    rw [Frame.complete,Frame.complete,pow_succ]; ring
  rw [z]
  convert mul_dvd_mul_left (s.complete r) f using 1
  unfold adjust L vary
  rw [map_mul,g,mul_pow,sub_eq_iff_eq_add.mp e,Frame.complete]
  ring

theorem adjust_length (l : Z.natDegree < n) (w : r*d+2*s.U^2 < n) :
    (adjust s r d Z T c t).natDegree < n := by
  refine (natDegree_add_le ..).trans_lt (max_lt (natDegree_mul_le.trans_lt ?_)
    (natDegree_mul_le.trans_lt ?_))
  · rwa [natDegree_C,zero_add]
  rw [natDegree_C,zero_add]
  have z := natDegree_sub_le ((X:ℤ[X])^d) 1
  rw [natDegree_X_pow,natDegree_one,max_eq_left (Nat.zero_le _)] at z
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ z) s.cycle_degree).trans_lt w

theorem adjust_flat (l : |4*t*c-T.eval 1| ≤ 8*c)
    (bnd : ∀ i, (D:ℤ)*|Z.coeff i| ≤ c*R)
    (hc : 0 < c) (u : D*8*(2^r*2^(2*s.U^2)) ≤ d^r*b) (i : ℕ) :
    (D:ℤ)*|(adjust s r d Z T c t).coeff i| ≤ (c*(d:ℤ)^r)*↑(R+b:ℕ) := by
  rw [adjust,coeff_add,coeff_C_mul,coeff_C_mul,Nat.cast_add]
  have x : (D:ℤ)*8*(2^r*2^(2*s.U^2)) ≤ (d:ℤ)^r*b := by exact_mod_cast u
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg D : (0:ℤ) ≤ D)).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℤ)^r)]
  have g := mul_le_mul l (s.smooth_peak r d i) (abs_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg D : (0:ℤ) ≤ D),
    mul_le_mul_of_nonneg_left (bnd i) (by positivity : (0:ℤ) ≤ (d:ℤ)^r),
    mul_le_mul_of_nonneg_left x hc.le]

end
end Shortest.Frequency
