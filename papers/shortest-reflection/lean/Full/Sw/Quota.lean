import Sw.Delay

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W M D R : ℕ} {F G H : ℤ[X]} {v w : Tag} {s : Frame}

structure Term (s : Frame) (v : Tag) (r n D R : ℕ) (A : ℤ[X]) where
  Z : ℤ[X]
  cost : ℤ
  positive : 0 < cost
  len : Z.natDegree < n
  flat : ∀ i, (D:ℤ)*|Z.coeff i| ≤ cost*R
  first : (X-1)^r ∣ Z
  others : ∀ w ∈ s.tests, w ≠ v → factor w ^ s.count w ∣ Z
  target : factor v ^ s.count v ∣ Z-C cost*A

theorem quota_arith {C x : ℤ} (pos : 0 < W) (h : 0 ≤ C)
    (l : (W:ℤ)*x ≤ C*d*2^b*M) (e : D*d*2^b*M ≤ W*k^b*p*R) :
    (D:ℤ)*x ≤ (k:ℤ)^b*C*p*R := by
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < W from by exact_mod_cast pos)
  have f : (D:ℤ)*d*2^b*M ≤ W*(k:ℤ)^b*p*R := by exact_mod_cast e
  calc
    _ = D*(W*x) := by ring
    _ ≤ D*(C*d*2^b*M) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = C*(D*d*2^b*M) := by ring
    _ ≤ C*(W*(k:ℤ)^b*p*R) := mul_le_mul_of_nonneg_left f h
    _ = _ := by ring

theorem Represent.term (hv : v ∈ s.tests) (h : Represent v F M)
    (eq : s.count v = b+1) (r : ℕ)
    (hit : factor v ^ s.count v ∣ C (p:ℤ)*G - (X^(idx v)-1)^b*F)
    (pos : 0 < W) (pk : 0 < k) (pp : 0 < p)
    (size : b*(idx v*k)+(s.padding r + W) ≤ n)
    (pay : D*(idx v)*2^b*M ≤ W*k^b*p*R) :
    Nonempty (Term s v r n D R G) := by
  obtain ⟨z⟩ := h.pulse hv r pos
  have hc := z.positive
  refine ⟨⟨_,(k:ℤ)^b*z.cost*p,by positivity,z.width k b size,?_,?_,?_,z.delay hv eq hit k⟩⟩
  · intro j
    exact quota_arith pos hc.le (z.limit pos k b j) pay
  · exact dvd_mul_of_dvd_right z.first _
  · intro w hw ne
    exact dvd_mul_of_dvd_right (z.others w hw ne) _

theorem Entry.term (hv : v ∈ s.flex) (h : Entry s v r G F)
    (pos : 0 < W) (pk : 0 < k)
    (size : s.start v*(idx v*k)+(s.padding r + W) ≤ n)
    (pay : D*(idx v)*2^s.start v*2*v.1^s.bill r v ≤ W*k^s.start v*R) :
    Nonempty (Term s v r n D R G) := by
  have mem := (mem_filter.mp hv).1
  have hp := (Frame.member.mp mem).1
  have g : ∀ i, |F.coeff i| ≤ ((v.1^(s.start v+s.bill r v):ℕ):ℤ) := by
    intro i; rw [Nat.cast_pow]; exact h.peak i
  have l := Represent.padded hp (h.len.trans_le (Nat.totient_le _)) g
  apply l.term (p:=v.1^s.start v) mem (Frame.full_step hv).symm r
      (by rw [Nat.cast_pow,map_pow]; exact h.hit) pos pk (pow_pos hp.pos _) size
  rw [pow_add]
  convert Nat.mul_le_mul_right (v.1^s.start v) pay using 1 <;> ring

end
end Shortest.Frequency
