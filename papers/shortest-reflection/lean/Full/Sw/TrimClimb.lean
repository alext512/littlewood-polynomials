import Sw.TrimLeading

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve Little Symmetry
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b m t' W M R : ℕ} {s : Frame}
variable {F A G S Z P Q T : ℤ[X]} {u y : ℤ} {w U : Seq ℝ}

variable {m t' : ℤ}

def remedy (P : ℤ[X]) (r d : ℕ) (Z T : ℤ[X]) (m t' : ℤ) :=
  C ((d:ℤ)^r)*Z + C (4*t'*m-T.eval 1)*((X^d-1)^r*P)

theorem remedy_cost (d : ℕ) (t' : ℤ) (e : Z - C m*A = piece P r*T) :
    piece P (r+1) ∣ remedy P r d Z T m t' - C (m*(d:ℤ)^r)*climb P r A t' := by
  let L := C ((d:ℤ)^r)*T+C (4*t'*m-T.eval 1)*(layer d 1)^r-C (m*(d:ℤ)^r)*C (4*t')
  have f : (X-1) ∣ L := by
    apply dvd_iff_isRoot.mpr
    simp only [IsRoot.def,L,eval_sub,eval_add,eval_mul,eval_pow,eval_C,layer_eval]
    ring
  have g : (X:ℤ[X])^d-1 = (X-1)*layer d 1 := (layer_line d).symm
  have z : piece P (r+1) = piece P r * (X-1) := by
    rw [piece,piece,pow_succ]; ring
  rw [z]
  convert mul_dvd_mul_left (piece P r) f using 1
  unfold remedy L climb
  rw [map_mul,g,mul_pow,sub_eq_iff_eq_add.mp e,piece]
  ring

theorem remedy_length (hp : P.natDegree ≤ 2*s.U^2) (l : Z.natDegree < n) (w : r*d+2*s.U^2 < n) :
    (remedy P r d Z T m t').natDegree < n := by
  refine (natDegree_add_le ..).trans_lt (max_lt (natDegree_mul_le.trans_lt ?_)
    (natDegree_mul_le.trans_lt ?_))
  · rwa [natDegree_C,zero_add]
  rw [natDegree_C,zero_add]
  have z := natDegree_sub_le ((X:ℤ[X])^d) 1
  rw [natDegree_X_pow,natDegree_one,max_eq_left (Nat.zero_le _)] at z
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ z) hp).trans_lt w

theorem climb_clear (P : ℤ[X]) (r : ℕ) (A : ℤ[X]) (t' : ℤ) :
    C (4:ℤ) ∣ climb P r A t' - A := by
  rw [climb,add_sub_cancel_left,map_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

theorem climb_odd (a : Parity n A) (P : ℤ[X]) (r : ℕ) (t' : ℤ) :
    Parity n (climb P r A t') := by
  rw [Parity,climb,add_sub_right_comm,map_mul]
  apply dvd_add a
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (_root_.map_dvd C (by decide : (2:ℤ) ∣ 4)) _) _

theorem climb_len (hp : P.natDegree ≤ 2*s.U^2) (a : A.natDegree < n) (l : r+2*s.U^2 < n) (t' : ℤ) :
    (climb P r A t').natDegree < n := by
  refine (natDegree_add_le ..).trans_lt (max_lt a (natDegree_mul_le.trans_lt ?_))
  rw [natDegree_C,add_zero]
  have z : ((X:ℤ[X])-1).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  apply natDegree_mul_le.trans_lt
  rw [natDegree_pow,z,mul_one]
  exact (Nat.add_le_add_left hp r).trans_lt l

end Refinement

end
end Shortest.Frequency
