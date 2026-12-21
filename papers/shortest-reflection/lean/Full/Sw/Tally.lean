import Sw.Match

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W M D R : ℕ} {F G H S : ℤ[X]} {v w : Tag} {s : Frame}
variable {pay : Tag → ℕ}

def CanPay (s : Frame) (v : Tag) (r n D R : ℕ) :=
  ∃ W k : ℕ, 0 < W ∧ 0 < k ∧ s.start v*(idx v*k)+(s.padding r + W) ≤ n ∧
    D*(idx v)*2^s.start v*2*v.1^s.bill r v ≤ W*k^s.start v*R

structure Invoice (s : Frame) (r n D R M : ℕ) (pay : Tag → ℕ) : Prop where
  full : ∑ v ∈ s.flex, pay v ≤ R
  main : ∃ W : ℕ, 0 < W ∧ s.padding r+W ≤ n ∧ D*s.Q*M ≤ W*pay s.endTag
  rest : ∀ v ∈ s.fresh, CanPay s v r n D (pay v)

theorem Invoice.local_terms (g : Invoice s r n D R M pay) (h : Represent s.endTag S M)
    (q : Opened s n r S F) (z : ∀ v ∈ s.fresh, ∃ Y, Entry s v r F Y) :
    ∀ v ∈ s.flex, Nonempty (Term s v r n D (pay v) F) := by
  intro v hv
  by_cases e : v=s.endTag
  · subst v
    obtain ⟨W,a,b,c⟩ := g.main
    refine h.term s.end_mem (b:=0) (p:=1) s.end_count r ?_ a (k:=1) one_pos one_pos
      (by simpa using b) ?_
    · have u := dvd_neg.mpr q.endHit
      rw [s.end_count,pow_one,Nat.cast_one,map_one,one_mul,pow_zero,one_mul,← neg_sub]
      exact u
    · simpa only [pow_zero,mul_one] using c
  · have u : v ∈ s.fresh := mem_erase.mpr ⟨e,hv⟩
    obtain ⟨Y,y⟩ := z v u
    obtain ⟨W,k,b,c,d,hc⟩ := g.rest v u
    exact y.term hv b c d hc

structure Matched (s : Frame) (r n D R : ℕ) (S : ℤ[X]) where
  A : ℤ[X]
  Z : ℤ[X]
  cost : ℤ
  positive : 0 < cost
  odd : Parity n A
  lenA : A.natDegree < n
  lenZ : Z.natDegree < n
  initial : s.beginning r ∣ A
  prescribed : phi s.Q ∣ S-A
  agrees : s.complete r ∣ Z-C cost*A
  flat : ∀ i, (D:ℤ)*|Z.coeff i| ≤ cost*R

theorem Invoice.matching (g : Invoice s r n D R M pay) (h : Represent s.endTag S M)
    (a : Admitted s n r S) : Nonempty (Matched s r n D R S) := by
  obtain ⟨A,q,z⟩ := a.rounded
  obtain ⟨T⟩ := portion (Nat.zero_lt_of_lt q.len) (filter_subset _ _) (g.local_terms h q z)
  refine ⟨⟨A,T.Z,T.cost,T.positive,q.odd,q.len,T.len,q.start,q.endHit,T.matching q.start,
    fun i => (T.flat i).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.full) T.positive.le

end
end Shortest.Frequency
