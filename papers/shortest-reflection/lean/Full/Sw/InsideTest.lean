import Sw.CloseCosts

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

theorem price_test (e : Biased.energy w u ≤ 2^73) (bd : Biased.bounded w)
    (tiny : ∀ i, |u i| < Real.exp (-21000) ∨ Biased.variance (w i)=0)
    (eq : ∃ z : ℤ, (∑ i, w i*u i) - ∑ i, (g i:ℝ) = 2*z) :
    Biased.Tested w u g := by
  refine ⟨?_,?_,eq⟩
  · intro i
    rcases tiny i with h|h
    · exact square_item ((h.trans exp_small).le.trans (by norm_num))
    rw [h]; norm_num
  have t := mul_le_mul_of_nonneg_left e (Real.exp_pos (-21000)).le
  have g : Real.exp (-21000)*2^73 ≤ 1/512 :=
    le_trans (mul_le_mul_of_nonneg_right exp_small.le (by positivity)) (by norm_num)
  apply le_trans _ (t.trans g)
  rw [Biased.energy,mul_sum]
  apply sum_le_sum
  intro i _
  rcases tiny i with h|h
  · exact cubic_item (bd i) h.le
  simp [h]

theorem Valid.test (pass : Valid V Q w x) (hi : k ≤ 168781724) (hq : NormQ Q)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees V w x)
    (le : ∀ i, 2*∑ j, |V j i| < (Q:ℤ)) :
    Biased.Test (raised V x) (headed w) (rowRound (raised V x) Q) := by
  refine ⟨eq.budget bd.bounded le,headed_bounded bd.bounded,frac_near (raised V x),?_⟩
  intro a e
  have E : Biased.energy (headed w) (frac (raised V x) a) ≤ 2^73 :=
    e.trans (hq.budget hi).2
  have z := E
  rw [frac_energy] at z
  obtain ⟨small,dot⟩ := pass a z
  refine price_test E (headed_bounded bd.bounded) ?_
    (odd_phase a odd.headed (reading_zero V x) (headed_dot V a dot))
  intro i
  cases i using Fin.cases with
  | zero => right; simp [Biased.variance]
  | succ i => left; change |frac (raised V x) a _| < _; rw [frac_succ]; exact small i

theorem Valid.hit (pass : Valid V Q w x) (pk : 0 < k) (hi : k ≤ 168781724) (hq : NormQ Q)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees V w x)
    (le : ∀ i, 2*∑ j, |V j i| < (Q:ℤ)) : ∃ y, Reached V w x y := by
  obtain ⟨_,e,g⟩ := Biased.support hq.two pk (pass.test hi hq bd odd eq le)
  exact ⟨_,recover_row e g⟩

end Criteria

end
end Shortest.Frequency
