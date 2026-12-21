import Sw.Spin
import Sw.FourRows
import Sw.Minima31

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Sieve Reflection
set_option exponentiation.threshold 6000000

variable {N s ρ C R w v j : ℕ} {f z : Word}

theorem piece_wins (H : Profile 31 29791 1151147 s ρ (poly N f) z)
    (st : s < 31) (hu : Signs N f) (hN : Shortest.Cap N C)
    (hR : N%1847042 = 29791*R) (hj : j < 29791) (hv : v ≤ 31)
    (shape : ∀ i < 31, raw R ((i+v)%31) = if i < w then 1 else 0) :
    Grid31.Wins w C s 0 (rot v (piece z j)) := by
  have hl : SmallRows s (piece z j) := H.low j hj
  refine ⟨⟨?_,hl.spin st _ hv,.inl rfl⟩,?_⟩
  · intro i hi
    have he := piece_cap (i:=(i+v)%31) H hu (D:=scale31) rfl hN hR hj (by omega)
    rw [shape i hi] at he
    exact he
  · rw [rot_sum]
    exact H.balance j hj

theorem triple_cap (a : Shortest.Cap N 4) (p : N%1847042 = 29791*42) (sg : Signs N f) :
    ¬Vanishes N 1028812403775 f := by
  intro o
  obtain ⟨z,hz⟩ := thirty_one (s:=15) (ρ:=0) (by decide) (by decide) (by decide)
    (under_cap a (by decide)) sg o
  exact Grid31.g3end ⟨_,piece_wins hz (by decide) sg a p (j:=0) (by decide) (v:=11) (by decide)
    (by intro i hi; unfold raw; split_ifs <;> omega)⟩

theorem critical_maximum :
    (∃ f, Signs (3*large) f ∧ Exact (3*large) 1028812403774 f) ∧
    ∀ f, Signs (3*large) f → ¬Vanishes (3*large) 1028812403775 f := by
  obtain ⟨f,s,o,_⟩ := exact_triple (r:=1028812403774) (by decide) le_rfl
  exact ⟨⟨f,s,o⟩,fun _ => triple_cap large_window.caps.2.2 (triple_position large_window)⟩

/-- All order, reflection and length claims of Theorem 2. -/
theorem first_minima :
    (∀ r, 1028812373984 ≤ r → r ≤ 1028812403774 →
      Requested r false (3*large) ∧ Requested r true (4*large) ∧
      Least (Flexible r) (4*large) ∧ Failure (3*large) r) ∧
    (∀ f, Signs (3*large) f → Vanishes (3*large) 1028812373984 f →
      ¬EitherSign (3*large) f) ∧
    (∃ f, Signs (3*large) f ∧ Exact (3*large) 1028812403774 f) ∧
    ∀ f, Signs (3*large) f → ¬Vanishes (3*large) 1028812403775 f :=
  ⟨fun _ => critical_minima,large_exclusions.2.2,critical_maximum⟩

end
end Shortest.Frequency
