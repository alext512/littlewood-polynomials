import Sw.FourReady
import Sw.Mirrored

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection
set_option exponentiation.threshold 6000000

variable {B n r : ℕ}

theorem exact_quadruple (lo : 1028811986701 ≤ r) (hi : r ≤ 1028812403774) :
    ∃ f, Signs (4*large) f ∧ Exact (4*large) r f ∧
      X^frame31.Q-1 ∣ fourLead r - poly (4*large) f ∧ Prescribed (4*large) r f := by
  obtain ⟨_,_,a,p⟩ := four_ready lo hi
  exact a.reflects (Even.mul_right (by decide : Even (4:ℕ)) _) (four_symmetric r) p
    (large_survey (by omega) (by omega)
      (large_binary.trans (Nat.le_mul_of_pos_left _ (by decide)))) (by decide)

theorem prescribed_either {f : Word} (p : Prescribed n r f) : EitherSign n f := by
  unfold Prescribed at p
  rcases sign_cases r with a|a <;> rw [a] at p
  · exact Or.inl p
  · exact Or.inr p

theorem reflected_hit (n r : ℕ) (np : 0 < n)
    (e : ∃ f, Signs n f ∧ Exact n r f ∧ Prescribed n r f)
    (b : ∀ m, Flexible r m → n ≤ m) :
    Requested r true n ∧ Least (Flexible r) n := by
  obtain ⟨f,s,o,p⟩ := e
  have t := prescribed_either p
  refine ⟨least_pair ⟨np,f,s,o.1,fun _ => o.2,fun _ => p⟩ ?_,⟨⟨np,f,s,o.1,t⟩,b⟩⟩
  rintro m ⟨mp,g,u,v,_,h⟩
  exact b m ⟨mp,g,u,v,prescribed_either (h rfl)⟩

theorem critical_minima (lo : 1028812373984 ≤ r) (hi : r ≤ 1028812403774) :
    Requested r false (3*large) ∧ Requested r true (4*large) ∧
      Least (Flexible r) (4*large) ∧ Failure (3*large) r := by
  obtain ⟨a,b⟩ := every_failure lo hi
  obtain ⟨f,s,o,_,p⟩ := exact_quadruple (le_trans (by decide) lo) hi
  have y := reflected_hit _ _ (Nat.mul_pos (by decide) large_window.positive) ⟨f,s,o,p⟩ b
  exact ⟨a.2.1,y.1,y.2,a⟩

end
end Shortest.Frequency
