import LocalXII.NetSample

namespace LocalXII
open Polynomial Finset
noncomputable section

namespace Sampling
open scoped Classical
variable {d n r m k j i u q b t a h v : ℕ} {p : ℂ[X]} {x y : ℝ}
open SignReserve
variable {L G : ℤ[X]} {w : ℕ}
def last (d q n : ℕ) := Nat.log q ((n-1)/N d)
def widthAt (d q n u : ℕ) :=
  if u = last d q n then topWidth n q u else M d q

theorem last_room (long : N d < n) (_hq : 0 < q) :
    N d * q^last d q n < n := by
  have pos := (W_pos d).trans_le (N_big d)
  have k : 0 < (n-1)/N d := Nat.div_pos (by omega) pos
  have hh : q^last d q n * N d ≤ n-1 :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self _ k.ne')
  rw [mul_comm]
  omega

theorem last_size (long : N d < n) (hq : 1 < q) :
    N d < topWidth n q (last d q n) ∧ topWidth n q (last d q n) < M d q := by
  have pos := (W_pos d).trans_le (N_big d)
  refine ⟨(top_iff _ (by omega) (by omega)).mpr (last_room long (by omega)),?_⟩
  have h : (n-1)/N d < q^(last d q n+1) := Nat.lt_pow_succ_log_self hq _
  rw [Nat.div_lt_iff_lt_mul pos,pow_succ] at h
  rw [topWidth,M,Nat.succ_lt_succ_iff,Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
  exact h.trans_eq (by ring)

theorem fits (long : N d < n) (hq : 1 < q) (hu : u ≤ last d q n)
    (hj : j < widthAt d q n u) : j*q^u < n := by
  unfold widthAt at hj
  split at hj
  · exact (top_iff n (by omega) (by omega)).mp hj
  · have le : u+1 ≤ last d q n := by omega
    refine lt_of_le_of_lt ?_ (last_room long (show 0 < q by omega))
    calc
      _ ≤ (q*N d)*q^u := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)
      _ = N d * q^(u+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) le)

end Sampling

end
end LocalXII
