import SignReserve.Parity

namespace SignReserve
open Finset Polynomial
noncomputable section

/-- Coordinatewise parity describes exactly the coset of odd integer representatives. -/
theorem coset {L G : ℤ[X]} {d n : ℕ} (g : GcdOf L d G) (rn : G.natDegree ≤ n)
    (a : ZV G.natDegree) :
    OddOn (column G) n a ↔ ∃ z : ℕ → ℤ, ∑ i ∈ range n, (1+2*z i) • column G i = a := by
  constructor
  · intro odd
    obtain ⟨v,hv⟩ := odd.twice
    let z (i : ℕ) := if hi : i < G.natDegree then v ⟨i,hi⟩ else 0
    have e : ∑ i ∈ range n, z i • column G i = v := by
      rw [← sum_subset (range_mono rn) (fun i _ hi => by simp [z,mt mem_range.mpr hi]),
        ← Fin.sum_univ_eq_sum_range]
      simpa only [z,dif_pos (Fin.isLt _)] using basis_start g v
    refine ⟨z,?_⟩
    simp only [add_smul,one_smul,mul_smul,sum_add_distrib,← Finset.smul_sum,e,← hv]
    abel
  · rintro ⟨z,rfl⟩ i
    rw [sum_apply,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    rw [Pi.smul_apply,smul_eq_mul,add_mul,one_mul,add_sub_cancel_left,mul_assoc]
    exact dvd_mul_right _ _

end
end SignReserve
