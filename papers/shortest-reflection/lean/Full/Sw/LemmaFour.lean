import Sw.ThroughRows

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

open Reflection

theorem lemma_four_at (e : NormQ Q) (h : r ≤ 168781723) (pn : 2 ≤ n) (hn : n ≤ 2^61182)
    (even : Even n) (b : Bool) (anti : b = true → Anti w ∧ Anti x)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees (naturalTable n (r+1)) w x)
    (et : Exact n r (extendFin x))
    (pass : Meets (readTable b n (r+1)) Q w x) :
    ∃ y : Fin n → ℤ, Signs n (extendFin y) ∧ Exact n r (extendFin y) ∧
      (b = true → Signed n (-1) (extendFin y)) ∧ ∀ j : Fin (r+1),
        Reflection.moment n (extendFin y) j.val = Reflection.moment n (extendFin x) j.val := by
  obtain ⟨y,s,t,g⟩ := words e (Nat.succ_pos r) (Nat.succ_le_succ h) pn hn even b anti bd odd eq pass
  exact ⟨y,s,exact_transfer et g,t,fun j => (ready_read y j).symm.trans ((g j).trans (ready_read x j))⟩

theorem lemma_four (h : r ≤ 168781723) (pn : 2 ≤ n) (hn : n ≤ 2^61182)
    (even : Even n) (anti : Odd r → Anti w ∧ Anti x)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees (naturalTable n (r+1)) w x)
    (et : Exact n r (extendFin x))
    (pass : Meets (readTable (decide (Odd r)) n (r+1)) paperQ w x) :
    ∃ y : Fin n → ℤ, Signs n (extendFin y) ∧ Exact n r (extendFin y) ∧
      (Odd r → Prescribed n r (extendFin y)) ∧ ∀ j : Fin (r+1),
        Reflection.moment n (extendFin y) j.val = Reflection.moment n (extendFin x) j.val := by
  obtain ⟨y,s,t,g,f⟩ := lemma_four_at paper_modulus h pn hn even (decide (Odd r))
    (fun z => anti (of_decide_eq_true z)) bd odd eq et pass
  refine ⟨y,s,t,fun z => ?_,f⟩
  rw [Prescribed,z.neg_one_pow]
  exact g (decide_eq_true z)

end Criteria

end
end Shortest.Frequency
