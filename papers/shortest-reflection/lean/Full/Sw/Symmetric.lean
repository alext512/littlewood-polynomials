import Sw.Front

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {v : Tag} {s : Frame} {n i k q m d r u a b : ℕ} {F A G H D P Q S T : ℤ[X]} {σ : ℤ}

def flipAt (n r : ℕ) (F : ℤ[X]) := C ((-1:ℤ)^r)*reflect n F

theorem flipAt_len (l : F.natDegree ≤ n) : (flipAt n r F).natDegree ≤ n := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact mirror_len l

theorem flipAt_twice (n r : ℕ) (F : ℤ[X]) : flipAt n r (flipAt n r F) = F := by
  rw [flipAt,flipAt,reflect_C_mul,mirror_twice,←mul_assoc,sign_identity,one_mul]

theorem flipAt_sub (n r : ℕ) (F G : ℤ[X]) :
    flipAt n r (F-G) = flipAt n r F - flipAt n r G := by
  simp only [flipAt,reflect_sub,mul_sub]

theorem flipAt_prod (l : (P*F).natDegree ≤ n) (p : P ≠ 0)
    (h : P.reverse = C ((-1:ℤ)^r)*P) :
    flipAt n r (P*F) = P * reflect (n-P.natDegree) F := by
  rw [flipAt,mirror_product l p,h,←mul_assoc,←mul_assoc,sign_identity,one_mul]

theorem symmetrical (p : P.Monic) (h : P.reverse=C ((-1:ℤ)^r)*P) (l : F.natDegree ≤ n)
    (dv : P ∣ F-flipAt n r F) (e : C (2:ℤ) ∣ F-flipAt n r F) :
    ∃ G, G.natDegree ≤ n ∧ C (2:ℤ) ∣ F-G ∧ P ∣ F-G ∧ G=flipAt n r G := by
  by_cases z : F-flipAt n r F = 0
  · exact ⟨F,l,by simp,by simp,sub_eq_zero.mp z⟩
  obtain ⟨T,eq⟩ := dv
  have b : (P*T).natDegree ≤ n := by
    rw [←eq]; exact (natDegree_sub_le ..).trans (max_le l (flipAt_len l))
  have a : T.natDegree + P.natDegree ≤ n := by
    rw [natDegree_mul p.ne_zero (right_ne_zero_of_mul (eq ▸ z))] at b
    omega
  have g : reflect (n-P.natDegree) T = -T := by
    apply mul_left_cancel₀ p.ne_zero
    rw [←flipAt_prod b p.ne_zero h,mul_neg,←eq,flipAt_sub,flipAt_twice,neg_sub]
  obtain ⟨U,hU,cU,te⟩ := mirror_split (by omega : T.natDegree ≤ n-P.natDegree)
    g (even_right p (eq ▸ e))
  have L : (P*U).natDegree ≤ n := natDegree_mul_le.trans (by omega)
  refine ⟨F-P*U,(natDegree_sub_le ..).trans (max_le l L),?_,?_,?_⟩
  · rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_right cU _
  · rw [sub_sub_cancel];exact dvd_mul_right ..
  · rw [flipAt_sub,flipAt_prod L p.ne_zero h]
    rw [te,mul_sub] at eq
    rw [←sub_eq_zero,show F-P*U-(flipAt n r F-P*reflect (n-P.natDegree) U) =
      (F-flipAt n r F)-(P*U-P*reflect (n-P.natDegree) U) by ring,eq,sub_self]

end
end Shortest.Frequency
