import LocalXII.TheoremD
import SignReserve.Edge

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Boundary
open SignReserve
open scoped Classical

variable {n : ℕ} {f : ℕ → ℤ}

/-- The counting row already prevents an unrestricted-subset guarantee. -/
theorem subset (bits : ∀ i < n, Bit (f i)) {M : ℝ} (big : 2*M < n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ M < |∑ i ∈ S, (f i:ℝ)| := by
  let A := (range n).filter (fun i => f i = 1)
  let B := (range n).filter (fun i => ¬f i = 1)
  have card : A.card + B.card = n := by
    simpa [A,B] using filter_card_add_filter_neg_card_eq_card (s:=range n) (fun i => f i = 1)
  have cost : 2*M < (A.card:ℝ)+B.card := by rwa [← Nat.cast_add,card]
  by_cases e : M < A.card
  · refine ⟨A,filter_subset _ _,?_⟩
    have q : ∑ i ∈ A, (f i:ℝ) = ∑ _i ∈ A, (1:ℝ) := by
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,Int.cast_one]
    rw [q]
    simpa using e
  · refine ⟨B,filter_subset _ _,?_⟩
    have q : ∑ i ∈ B, (f i:ℝ) = ∑ _i ∈ B, (-1:ℝ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨fit,ne⟩ := mem_filter.mp hi
      have hh := bits i (mem_range.mp fit)
      have neg : f i = -1 := by unfold Bit at hh; omega
      rw [neg]; norm_num
    have b : M < B.card := by linarith
    rw [q]
    simpa using b

theorem blank_offer (G : ℤ[X]) (n : ℕ) :
    Offer (fun _ => 0) (LocalXII.spectrum G) 2 n 2 := by
  refine ⟨by norm_num,?_⟩
  intro s hs _
  simpa [priceAt,F167.factor] using (show (s:ℝ) ≤ 2 by exact_mod_cast (mem_Icc.mp hs).2)

theorem blank_slack (n : ℕ) :
    Slack (layers 2 (fun _ => 0)) n (fun _ => 1) (fun _ => 0) none 1 := by
  refine ⟨by norm_num,le_rfl,by simp [AllOdd],?_,by simp,by trivial⟩
  simp [Agree,layers]

end Boundary

end
end LocalXII
