import Sw.Obtain
import Sw.MainMatch
import Sw.Minimum

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection
set_option exponentiation.threshold 6000000

theorem critical_signs {r : ℕ} (a : 725000 ≤ r) (b : r ≤ 1028812403774) :
    ∃ f, Signs (3*large) f ∧ Vanishes (3*large) r f := by
  obtain ⟨g⟩ := critical_balance (lt_of_lt_of_le (by decide) a) b
  have t := large_survey a (b.trans (by decide))
    (large_binary.trans (Nat.le_mul_of_pos_left large (by decide : 0 < 3)))
  exact plain_signs t g (by decide) (by norm_num [maxFee,denom])

theorem shortest_counterexample :
    ∃ r, 1028812403774 ≤ r ∧ r < 3*large ∧ Failure (3*large) r := by
  obtain ⟨f,s,o⟩ := critical_signs (by decide : 725000 ≤ 1028812403774) le_rfl
  have p := Nat.mul_pos (by decide : 0 < 3) large_window.positive
  obtain ⟨r,h,u,e⟩ := actual p s o
  exact ⟨r,h,u,sufficient_exact (le_trans (by decide : 1028812373984 ≤ 1028812403774) h)
    ⟨f,s,e⟩⟩

theorem polynomial_counterexample :
    ∃ r, 1028812403774 ≤ r ∧ r < 3*large ∧
    (∃ f, Signs (3*large) f ∧ (X-1)^r ∣ poly (3*large) f ∧
       ¬(X-1)^(r+1) ∣ poly (3*large) f) ∧
    (∀ m, 0 < m → ∀ f, Signs m f → (X-1)^r ∣ poly m f →
      3*large ≤ m ∧ (EitherSign m f → 4*large ≤ m)) := by
  obtain ⟨r,h,u,f⟩ := shortest_counterexample
  refine ⟨r,h,u,f.literal.2.2.1,fun m p w s d => ?_⟩
  exact lower_large (le_trans (by decide : 1028812373984 ≤ 1028812403774) h) p s
    (order_iff.mpr d)

theorem ordinary_minimum {r : ℕ} (a : 1028812373984 ≤ r) (b : r ≤ 1028812403774) :
    Possible r false false (3*large) ∧
      (∀ m, Possible r false false m → 3*large ≤ m) ∧
      ∀ m, Flexible r m → 4*large ≤ m := by
  obtain ⟨f,s,o⟩ := critical_signs (le_trans (by decide) a) b
  refine ⟨⟨Nat.mul_pos (by decide) large_window.positive,f,s,o,by simp,by simp⟩,?_,?_⟩
  · rintro m ⟨p,g,t,u,_⟩
    exact (lower_large a p t u).1
  rintro m ⟨p,g,t,u,z⟩
  exact (lower_large a p t u).2 z

end
end Shortest.Frequency
