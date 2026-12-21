import Sw.Pad

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W : ℕ} {F G : ℤ[X]} {v w : Tag} {s : Frame}

structure Pulse (s : Frame) (v : Tag) (r W M : ℕ) (F : ℤ[X]) where
  Z : ℤ[X]
  cost : ℤ
  positive : 0 < cost
  len : Z.natDegree < s.padding r + W
  flat : ∀ i, (W:ℤ)*|Z.coeff i| ≤ cost*(idx v)*M
  first : (X-1)^r ∣ Z
  others : ∀ w ∈ s.tests, w ≠ v → factor w ^ s.count w ∣ Z
  target : factor v ∣ Z-C cost*F

theorem Represent.pulse (hv : v ∈ s.tests) (h : Represent v F n) (r : ℕ)
    (pos : 0 < W) : Nonempty (Pulse s v r W n F) := by
  obtain ⟨y,c,hc,hp,z,hb,dv⟩ := h.data
  let L := layer (idx v) 1
  let R := s.pad r v
  let B := layer W 1
  let Z := tint y (L * (R * B))
  have p := Frame.pad_average hv r
  have pq := idx_pos hv
  have ll := Average.layer pq 1
  have e : L * (R * B) = s.pad r v * (L*B) := mul_left_comm _ _ _
  refine ⟨⟨Z,(c:ℤ)*R.eval 1*W,mul_pos (mul_pos (by positivity) p.1) (by positivity),?_,?_,?_,?_,?_⟩⟩
  · apply (tint_len _ _).trans_lt
    rw [←mul_assoc]
    exact natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (Frame.pad_size hv r) (layer_width pos))
  · intro j
    have cap := (ll.mul p).2 _ _ zero_le_one (Shortest.Frequency.flat W) j
    rw [eval_mul,layer_eval,mul_one,mul_assoc (layer (idx v) 1)] at cap
    change (W:ℤ)*|(tint y (L * (R * B))).coeff j| ≤ _
    rw [tint_coeff,abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (hb j) cap (abs_nonneg _) (by positivity))
      (by positivity : 0 ≤ (W:ℤ))) ?_
    unfold R
    exact le_of_eq (by ring)
  · unfold Z
    rw [e]
    exact Frame.pad_zero z _ _
  · intro w hw ne
    unfold Z
    rw [e]
    exact Frame.pad_other hv hw ne hp z _
  · have g := (cyclotomic.dvd_X_pow_sub_one (idx v) ℤ).trans (hp.read pq (R*B))
    rw [eval_mul,show B.eval 1=(W:ℤ) by exact layer_eval W 1] at g
    have m := dvd_add g (dvd_mul_of_dvd_right dv (C (R.eval 1*(W:ℤ))))
    rw [mul_sub,sub_add_sub_cancel,← mul_assoc (C (R.eval 1*(W:ℤ))),← map_mul] at m
    rw [show (c:ℤ)*R.eval 1*W=R.eval 1*W*c by ring]
    exact m

end
end Shortest.Frequency
