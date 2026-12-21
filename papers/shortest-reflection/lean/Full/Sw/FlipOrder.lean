import Sw.EvenOpen

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

theorem cancel_two (p : P.Monic) (h : P ∣ C (2:ℤ)*F) : P ∣ F := by
  obtain ⟨G,eq⟩ := h
  obtain ⟨U,rfl⟩ := even_right p (show C (2:ℤ) ∣ P*G by rw [←eq];exact dvd_mul_right ..)
  refine ⟨U,?_⟩
  rw [mul_left_comm] at eq
  exact mul_left_cancel₀ (C_ne_zero.mpr (by decide : (2:ℤ) ≠ 0)) eq

theorem SymCycle.mean (z : SymCycle n r q S) (p : 0 < q)
    (len : F.natDegree < n) (h : X^q-1 ∣ S-F)
    (eq : C (2:ℤ)*G = F + flipAt (n-1) r F) : X^q-1 ∣ S-G := by
  have pm : ((X:ℤ[X])^q-1).Monic := by simpa using monic_X_pow_sub_C (1:ℤ) p.ne'
  apply cancel_two pm
  rw [mul_sub,eq]
  convert dvd_add h (z.move p len h) using 1
  norm_num
  ring

theorem eval_flip (l : F.natDegree ≤ n) : (reflect n F).eval 1 = F.eval 1 := by
  letI : Invertible (1:ℤ) := ⟨1,one_mul _,one_mul _⟩
  have e := eval₂_reflect_mul_pow (RingHom.id ℤ) 1 n F l
  simpa only [invOf_one,one_pow,mul_one] using e

theorem flip_order (l : F.natDegree < n) (d : (X-1)^r ∣ F)
    (p : ¬(X-1)^(r+1) ∣ F) (e : C (2:ℤ)*G = F + flipAt (n-1) r F) :
    (X-1)^r ∣ G ∧ ¬(X-1)^(r+1) ∣ G := by
  obtain ⟨Q,rfl⟩ := d
  let P : ℤ[X] := (X-1)^r
  have pm : P.Monic := (monic_X_sub_C (1:ℤ)).pow r
  have h : Q ≠ 0 := by intro z; apply p; rw [z,mul_zero]; exact dvd_zero _
  have g : (P*Q).natDegree ≤ n-1 := Nat.le_sub_one_of_lt l
  have a : Q.natDegree ≤ n-1-P.natDegree := by rw [natDegree_mul pm.ne_zero h] at g; omega
  rw [flipAt_prod g pm.ne_zero (flip_first r),←mul_add] at e
  constructor
  · exact cancel_two pm ⟨_,e⟩
  intro hi
  have k := dvd_mul_of_dvd_right hi (C (2:ℤ))
  rw [e,pow_succ] at k
  have c := (mul_dvd_mul_iff_left pm.ne_zero).mp k
  have z : ((X:ℤ[X])-C (1:ℤ)) ∣ Q+reflect (n-1-P.natDegree) Q := by rwa [map_one]
  rw [dvd_iff_isRoot,IsRoot.def,eval_add,eval_flip a] at z
  apply p
  rw [pow_succ]
  apply mul_dvd_mul_left
  rw [←map_one (C : ℤ →+* ℤ[X]),dvd_iff_isRoot,IsRoot.def]
  omega

end
end Shortest.Frequency
