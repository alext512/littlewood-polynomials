import SignReserve.Nearest
import SignReserve.Parity
import SignReserve.Reserve

namespace SignReserve
open Finset
noncomputable section

variable {r n : ℕ} {S B : Finset ℕ} {V : ℕ → ZV r} {a v : ZV r} {p e : ℕ → ℤ}

/-- The residual correction leaves every exterior sign untouched. -/
theorem Universal.correct (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (he : ∀ i ∈ range n \ (S ∪ B), Bit (e i))
    (eq : (a - ∑ i ∈ B, p i • V i) - ∑ i ∈ range n \ (S ∪ B), e i • V i = (2:ℤ) • v)
    (light : Light V n v) :
    Keeps V n B S p e a := by
  have full := assemble ss bs dis bits he (u v light)
  rw [← eq] at full
  convert full using 1
  abel

theorem Universal.integral (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (he : ∀ i ∈ range n \ (S ∪ B), Bit (e i))
    (odd : OddOn V n a) :
    ∃ v, (a - ∑ i ∈ B, p i • V i) - ∑ i ∈ range n \ (S ∪ B), e i • V i = (2:ℤ) • v := by
  obtain ⟨v,hv⟩ := odd.difference (assemble ss bs dis bits he u.zero).realizes.signed
  exact ⟨v,by rw [←hv]; abel⟩

/-- Any sparse solution and its pointwise nearest signs can be used. -/
theorem Universal.after_rounding (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn V n a) {f : ℕ → ℝ}
    (cap : ∀ i ∈ range n \ (S ∪ B), |f i| ≤ 1)
    (rep : ∑ i ∈ range n \ (S ∪ B), f i • realCol V i = toR (a - ∑ i ∈ B, p i • V i))
    (few : (interior (range n \ (S ∪ B)) f).card ≤ r) :
    Keeps V n B S p (fun i => near (f i)) a := by
  have he (i) (_ : i ∈ range n \ (S ∪ B)) := near_bit (f i)
  obtain ⟨v,eq⟩ := u.integral ss bs dis bits he odd
  exact u.correct ss bs dis bits he eq (nearest_light sdiff_subset cap rep few eq)

theorem Universal.lift (u : Universal V n S)
    (ss : S ⊆ range n) (bs : B ⊆ range n) (dis : Disjoint S B)
    (bits : ∀ i ∈ B, Bit (p i)) (odd : OddOn V n a)
    (ext : Box V (range n \ (S ∪ B)) 1 (toR (a - ∑ i ∈ B, p i • V i))) :
    Realizes V n B p a := by
  obtain ⟨_,cap,rep,few⟩ := ext.sparse
  exact (u.after_rounding ss bs dis bits odd cap rep few).realizes

end
end SignReserve
