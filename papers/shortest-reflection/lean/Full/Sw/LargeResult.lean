import Sw.OrderTable
import Sw.Asym
import Sw.Peak
import Sw.Multiplicity

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Grid31 Sieve Reflection
set_option exponentiation.threshold 6000000

variable {h n i s ρ r : ℕ} {a b : Bool} {E : Finset ℕ} {u : Word}

/-- The minimum without a symmetry constraint can always be attained without
either symmetry. This includes the cases of equal minima. -/
theorem first_irregular (q : 0 < s) (st : s < 31) (l : ρ < 29791) :
    ∃ n, Requested (wide_order s ρ) false n ∧
        ∃ f, Signs n f ∧ Exact n (wide_order s ρ) f ∧ ¬EitherSign n f := by
  obtain ⟨i,p,o⟩ := (order_table q st l).2.2.1 false
  exact ⟨i*large,o,none_at p.1.1 q st l (lines i p.1.1) p.1.2⟩

theorem full_table (q : 0 < s) (st : s < 31) (l : ρ < 29791) :
    let r := wide_order s ρ
    (∀ h, 0 < h → ∀ a b,
      Reflection.Possible r a b (h*large) ↔ s ≤ score h r b) ∧
    (∀ h, 0 < h → (Flexible r (h*large) ↔ s ≤ freeScore h)) ∧
    (∀ b, ∃ i, First (fun h => score h r b) s i ∧ Requested r b (i*large)) ∧
    (∃ i, First freeScore s i ∧ Least (Flexible r) (i*large)) ∧
    (∀ n f, Signs n f → Vanishes n r f → n ≤ showUntil s*large → large ∣ n) ∧
    (∀ h, 0 < h → ∀ b, s ≤ score h r b →
      ∀ E u, Requests (h*large) E u → (b = true → Consistent (h*large) r E u) →
      ∃ f, Signs (h*large) f ∧ Exact (h*large) r f ∧
        Follows E u f ∧ (b = true → Prescribed (h*large) r f)) ∧
    ∃ n, Requested r false n ∧
        ∃ f, Signs n f ∧ Exact n r f ∧ ¬EitherSign n f := by
  obtain ⟨w,e,j,a,v⟩ := order_table q st l
  exact ⟨w,e,j,a,v,fun h hp _ u _ _ => sparse_at hp q st l (lines h hp) u,
    first_irregular q st l⟩

end
end Shortest.Frequency
