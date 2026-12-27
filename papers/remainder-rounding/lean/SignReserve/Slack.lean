import SignReserve.Box

namespace SignReserve
open Finset Polynomial
noncomputable section

def allowance (d n j b : ℕ) : ℝ := 1 - 8*(d:ℝ)^2*(j+2*(b:ℝ))/n

theorem allowance_eq (d n j b : ℕ) :
    allowance d n j b = 1 - rate d n*(j+2*(b:ℝ)) := by
  unfold allowance rate
  ring

/-- The extra charge for unavailable sites pays for the prescribed signs as well. -/
theorem exterior_of_full {L G : ℤ[X]} {n d j : ℕ} {S B : Finset ℕ}
    (h : Signed L d) (g : GcdOf L d G) (sub : S ⊆ range n) (bs : B ⊆ range n)
    (dis : Disjoint S B) (count : S.card ≤ j) (size : 16*d^2*(j+B.card+1) ≤ n)
    {p : ℕ → ℤ} (bits : ∀ i ∈ B, Bit (p i)) {a : ZV G.natDegree}
    (full : Box (column G) (range n) (allowance d n j B.card) (toR a)) :
    Box (column G) (range n \ (S ∪ B)) 1 (toR (a - ∑ i ∈ B, p i • column G i)) := by
  let V := column G
  let U := S ∪ B
  let R := realCol V
  have us : U ⊆ range n := union_subset sub bs
  have le : allowance d n j B.card ≤ 1 := by
    rw [allowance_eq]
    exact sub_le_self _ (mul_nonneg (rate_nonneg _ _) (by positivity))
  obtain ⟨f,cap,rep⟩ := full
  obtain ⟨c,cost,eq⟩ := charges dis bits (fun i hi => (cap i (us hi)).trans le) V
  have card : U.card ≤ j + B.card :=
    (card_union_le S B).trans (Nat.add_le_add_right count _)
  have size' := (Nat.mul_le_mul_left _ (Nat.add_le_add_right card 1)).trans size
  have cost' : ∑ i ∈ U, |c i| ≤ (j:ℝ) + 2*(B.card:ℝ) :=
    cost.trans (add_le_add (by exact_mod_cast count) le_rfl)
  have correct := transfer h g us size' c cost'
  have keep : Box V (range n \ U) (allowance d n j B.card) (∑ i ∈ range n \ U, f i • R i) :=
    ⟨f,fun i hi => cap i (mem_sdiff.mp hi).1,rfl⟩
  have combined := keep.add correct
  rw [allowance_eq,sub_add_cancel] at combined
  change Box V (range n \ U) 1
    ((∑ i ∈ range n \ U, f i • R i) + ∑ i ∈ U, c i • R i) at combined
  change (∑ i ∈ U, c i • R i) = (∑ i ∈ U, f i • R i) - toR (∑ i ∈ B, p i • V i) at eq
  change ∑ i ∈ range n, f i • R i = toR a at rep
  rw [eq,← add_sub_assoc,sum_sdiff us,rep,← toR_sub] at combined
  exact combined

end
end SignReserve
