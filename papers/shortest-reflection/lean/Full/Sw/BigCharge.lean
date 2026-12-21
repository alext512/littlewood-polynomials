import Sw.TrimStart
import Sw.LeanSites

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Refinement
open Sieve
set_option exponentiation.threshold 6000000

variable {v : Tag} {p i j d k n r a b c m t β W M D R : ℕ} {s : Frame}
variable {F A S Z : ℤ[X]} {w : Symmetry.Seq ℝ}

open Grid31
variable {pay : Tag → ℕ}

theorem extra_price (hv : v ∈ s.flex) (h : Wide s v r A F) :
    Wide s v (r+1) A F := by
  refine ⟨h.len,fun i => (h.peak i).trans ?_,h.hit⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_right₀ (by exact_mod_cast (Frame.flex_member s v hv).1.one_le)
  apply Nat.add_le_add_left
  have t : up r (idx v).totient ≤ up (r+1) (idx v).totient :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_succ _) _) _)
  rw [Frame.bill,Frame.bill]
  split
  · exact Nat.add_le_add_right t _
  exact Nat.add_le_add_right t _

theorem late_terms (g : PairedInvoice s (r+1) n D R M pay) (h : Represent s.endTag S M)
    (q : Opened s n r S F) (z : ∀ v ∈ s.fresh, ∃ Y, Wide s v r F Y) :
    ∀ v ∈ s.flex, Nonempty (Term s v (r+1) n D (pay v) F) := by
  intro v hv
  by_cases e : v=s.endTag
  · subst v
    obtain ⟨W,a,b,c⟩ := g.main
    refine h.term s.end_mem (b:=0) (p:=1) s.end_count (r+1) ?_ a (k:=1) one_pos one_pos
      (by simpa using b) ?_
    · have u := dvd_neg.mpr q.endHit
      rw [s.end_count,pow_one,Nat.cast_one,map_one,one_mul,pow_zero,one_mul,← neg_sub]
      exact u
    · simpa only [pow_zero,mul_one] using c
  · have u : v ∈ s.fresh := mem_erase.mpr ⟨e,hv⟩
    obtain ⟨Y,y⟩ := z v u
    obtain ⟨W,k,b,c,d,hc⟩ := g.rest v u
    exact (extra_price hv y).term hv b c d hc

theorem prepared_big (g : PairedInvoice s (r+1) n denom R M pay)
    (h : Represent s.endTag S M) (q : Opened s n r S A)
    (z : ∀ v ∈ s.fresh, ∃ Y, Wide s v r A Y) :
    ∃ t : Matched s r n denom R S, A=t.A ∧ (X-1)^(r+1) ∣ t.Z := by
  obtain ⟨T⟩ := portion (Nat.zero_lt_of_lt q.len) (filter_subset _ _) (late_terms g h q z)
  obtain ⟨B,e⟩ := lower_portion T (le_refl r)
  refine ⟨⟨A,B.Z,B.cost,B.positive,q.odd,q.len,B.len,q.start,q.endHit,B.matching q.start,
    fun i => (B.flat i).trans ?_⟩,rfl,e⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g.full) B.positive.le

theorem ordinary_big (g : PairedInvoice s (r+1) n denom R M pay)
    (h : Represent s.endTag S M) (a : Admitted s n r S) :
    ∃ t : Matched s r n denom R S, (X-1)^(r+1) ∣ t.Z := by
  obtain ⟨A,q,z⟩ := a.rounded
  have w : ∀ v ∈ s.fresh, ∃ Y, Wide s v r A Y := by
    intro v hv
    obtain ⟨Y,y⟩ := z v hv
    refine ⟨Y,y.len,fun i => (y.peak i).trans ?_,y.hit⟩
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  obtain ⟨t,_,e⟩ := prepared_big g h q w
  exact ⟨t,e⟩

end Refinement

end
end Shortest.Frequency
