import Sw.External

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n : ℕ} {F G H : ℤ[X]} {v : Tag} {s : Frame}

theorem prime_bridge (hp : Nat.Prime p) (e : d=p^(j+1)) :
    LocalDiv d (X^(p^j)-1) (C (p:ℤ)) := by
  have div : X^(p^j)-1 ∣ C (p:ℤ) - phi d := by
    refine (cycle_iff (pow_pos hp.pos _)).mpr ?_
    intro i _
    rw [e,phi_layer hp,map_sub]
    have a := layer_on_cycle (dvd_refl (p^j)) i p (1:ℤ[X])
    have b := scalar_slot (p^j) i (p:ℤ) 1
    rw [mul_one] at a b
    rw [a,b,sub_self]
  obtain ⟨P,hP⟩ := div
  exact ⟨P,by rw [← hP,sub_sub_cancel]⟩

theorem centered_integer (q : ℤ) (p : ℤ) (hp : 0 < p) : ∃ t, |q-2*p*t| ≤ p := by
  refine ⟨(q+p)/(2*p),?_⟩
  have h := Int.emod_add_ediv (q+p) (2*p)
  have := Int.emod_nonneg (q+p) (by omega : 2*p ≠ 0)
  have := Int.emod_lt_of_pos (q+p) (by omega : 0 < 2*p)
  rw [abs_le]
  constructor <;> omega

theorem centered_shift (F : ℤ[X]) (hd : 0 < d) {p : ℤ} (hp : 0 < p) :
    ∃ B Y : ℤ[X], Y.natDegree < d.totient ∧ (∀ i, |Y.coeff i| ≤ p) ∧
        phi d ∣ F-C (2*p)*B-Y := by
  obtain ⟨H,lt,div⟩ := reduce_one F hd
  choose t g using fun i => centered_integer (H.coeff i) p hp
  let B := poly d.totient t
  have len : B.natDegree < d.totient := poly_len (Nat.totient_pos.mpr hd)
  have h := natDegree_mul_le (p:=C (2*p)) (q:=B)
  rw [natDegree_C,zero_add] at h
  refine ⟨B,H-C (2*p)*B,lt_of_le_of_lt (natDegree_sub_le ..)
    (max_lt lt (h.trans_lt len)),?_,by rwa [sub_sub_sub_cancel_right]⟩
  intro i
  rw [coeff_sub,coeff_C_mul]
  rcases lt_or_ge i d.totient with hi|hi
  · rw [show B.coeff i = t i from Obstruction.polynomial_coeff _ _ _ hi]
    exact g i
  · rw [coeff_eq_zero_of_natDegree_lt (lt.trans_le hi),
        coeff_eq_zero_of_natDegree_lt (len.trans_le hi),mul_zero,sub_zero,abs_zero]
    exact hp.le

end
end Shortest.Frequency
