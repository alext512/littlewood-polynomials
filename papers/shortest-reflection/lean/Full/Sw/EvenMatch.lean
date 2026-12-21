import Sw.Paired
import Sw.Tally

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

variable {d m p i j b t a k n r u e W M D R : ℕ} {F G H S : ℤ[X]} {v w : Tag} {s : Frame}
variable {pay : Tag → ℕ}

theorem Wide.term (hv : v ∈ s.flex) (h : Wide s v r G F)
    (pos : 0 < W) (pk : 0 < k)
    (size : s.start v*(idx v*k)+(s.padding r + W) ≤ n)
    (pay : 2*D*(idx v)*2^s.start v*2*v.1^s.bill r v ≤ W*k^s.start v*R) :
    Nonempty (Term s v r n D R G) := by
  have mem := (mem_filter.mp hv).1
  have hp := (Frame.member.mp mem).1
  have g : ∀ i, |F.coeff i| ≤ ((2*v.1^(s.start v+s.bill r v):ℕ):ℤ) := by
    intro i; rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]; exact h.peak i
  have l := Represent.padded hp (h.len.trans_le (Nat.totient_le _)) g
  apply l.term (p:=v.1^s.start v) mem (Frame.full_step hv).symm r
      (by rw [Nat.cast_pow,map_pow]; exact h.hit) pos pk (pow_pos hp.pos _) size
  rw [pow_add]
  convert Nat.mul_le_mul_right (v.1^s.start v) pay using 1 <;> ring


structure PairedInvoice (s : Frame) (r n D R M : ℕ) (pay : Tag → ℕ) : Prop where
  full : ∑ v ∈ s.flex, pay v ≤ R
  main : ∃ W : ℕ, 0 < W ∧ s.padding r+W ≤ n ∧ D*s.Q*M ≤ W*pay s.endTag
  rest : ∀ v ∈ s.fresh, CanPay s v r n (2*D) (pay v)

theorem PairedInvoice.local_terms (g : PairedInvoice s r n D R M pay) (h : Represent s.endTag S M)
    (q : Opened s n r S F) (z : ∀ v ∈ s.fresh, ∃ Y, Wide s v r F Y) :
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

theorem PairedInvoice.matching (g : PairedInvoice s r n D R M pay) (h : Represent s.endTag S M)
    (a : Admitted s n r S) (z : SymCycle n r s.Q S) :
    ∃ t : Matched s r n D R S, Paired n r t.A := by
  obtain ⟨A,q,b,j⟩ := a.paired_set z _ (Subset.refl _)
  obtain ⟨T⟩ := portion (Nat.zero_lt_of_lt q.len) (filter_subset _ _) (g.local_terms h q j)
  refine ⟨⟨A,T.Z,T.cost,T.positive,q.odd,q.len,T.len,q.start,q.endHit,T.matching q.start,
    fun i => (T.flat i).trans ?_⟩,b⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.full) T.positive.le

end
end Shortest.Frequency
