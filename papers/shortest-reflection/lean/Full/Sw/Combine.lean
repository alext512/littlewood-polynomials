import Sw.Quota

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W M D R : ℕ} {F G H : ℤ[X]} {v w : Tag} {s : Frame}
variable {I : Finset Tag} {pay : Tag → ℕ}

structure Portion (s : Frame) (r n D : ℕ) (I : Finset Tag) (pay : Tag → ℕ) (A : ℤ[X]) where
  Z : ℤ[X]
  cost : ℤ
  positive : 0 < cost
  len : Z.natDegree < n
  flat : ∀ i, (D:ℤ)*|Z.coeff i| ≤ cost*(↑(∑ w ∈ I, pay w):ℤ)
  first : (X-1)^r ∣ Z
  others : ∀ w ∈ s.tests, w ∉ I → factor w ^ s.count w ∣ Z
  target : ∀ w ∈ I, factor w ^ s.count w ∣ Z-C cost*A

theorem peak_join {x y a b r c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (e : (D:ℤ)*|x| ≤ a*r) (f : (D:ℤ)*|y| ≤ b*c) :
    (D:ℤ)*|a*y+b*x| ≤ a*b*(r+c) := by
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (Nat.cast_nonneg D : (0:ℤ) ≤ D)).trans
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
  calc
    _ = b*(D*|x|)+a*(D*|y|) := by ring
    _ ≤ b*(a*r)+a*(b*c) := add_le_add (mul_le_mul_of_nonneg_left e hb.le)
      (mul_le_mul_of_nonneg_left f ha.le)
    _ = _ := by ring

theorem Portion.insert (A : Portion s r n D I pay F) (sub : I ⊆ s.tests) (hv : v ∈ s.tests) (ne : v ∉ I)
    (B : Term s v r n D (pay v) F) : Nonempty (Portion s r n D (insert v I) pay F) := by
  let Z := C B.cost*A.Z + C A.cost*B.Z
  refine ⟨⟨Z,B.cost*A.cost,mul_pos B.positive A.positive,?_,?_,?_,?_,?_⟩⟩
  · have l (k : ℤ) (H : ℤ[X]) (h : H.natDegree < n) :
        (C k*H).natDegree < n :=
      natDegree_mul_le.trans_lt (by rwa [natDegree_C,zero_add])
    exact (natDegree_add_le ..).trans_lt (max_lt (l _ _ A.len) (l _ _ B.len))
  · intro j
    rw [sum_insert ne,Nat.cast_add]
    unfold Z
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    exact peak_join B.positive A.positive (B.flat j) (A.flat j)
  · exact dvd_add (dvd_mul_of_dvd_right A.first _) (dvd_mul_of_dvd_right B.first _)
  · intro w hw nw
    rw [mem_insert,not_or] at nw
    exact dvd_add (dvd_mul_of_dvd_right (A.others w hw nw.2) _)
      (dvd_mul_of_dvd_right (B.others w hw nw.1) _)
  · intro w hw
    rcases mem_insert.mp hw with e|h
    · subst w
      have g := dvd_add (dvd_mul_of_dvd_right (A.others v hv ne) (C B.cost))
        (dvd_mul_of_dvd_right B.target (C A.cost))
      unfold Z
      rw [map_mul]
      convert g using 1
      ring
    · have g := dvd_mul_of_dvd_right (A.target w h) (C B.cost)
      unfold Z
      rw [map_mul]
      have hne : w ≠ v := fun f => ne (f ▸ h)
      have t := dvd_add g (dvd_mul_of_dvd_right (B.others w (sub h) hne) (C A.cost))
      convert t using 1
      ring

theorem portion (hn : 0 < n) (sub : I ⊆ s.tests)
    (f : ∀ v ∈ I, Nonempty (Term s v r n D (pay v) F)) :
    Nonempty (Portion s r n D I pay F) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨⟨0,1,by decide,by simpa using hn,by simp,dvd_zero _,by simp,by simp⟩⟩
  | @insert v I ne ih =>
    obtain ⟨A⟩ := ih (fun w h => sub (mem_insert_of_mem h))
      (fun w h => f w (mem_insert_of_mem h))
    obtain ⟨B⟩ := f v (mem_insert_self ..)
    exact A.insert (fun w h => sub (mem_insert_of_mem h)) (sub (mem_insert_self ..)) ne B

end
end Shortest.Frequency
