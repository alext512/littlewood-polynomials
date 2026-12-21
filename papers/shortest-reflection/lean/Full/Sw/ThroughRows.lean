import Sw.FoldTies

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

variable {A : Biased.Table (m+m) k} {W : Biased.Bias (m+m)} {Y : Fin (m+m) → ℤ}
  {a : Biased.Mode k Q}


theorem half_agreement (h : Agrees A W Y) (w : Anti W) (x : Anti Y) :
    Agrees (halfV (-1) A) (front W) (front Y) := by
  intro i
  rw [←reading_half, x.front_eq, ←h, pair_sum]
  apply sum_congr rfl
  intro j _
  simp only [halfV,totalV,front,rightOf,w (leftOf j),Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

open Reflection

theorem words (e : NormQ Q) (p : 0 < k) (h : k ≤ 168781724)
    (pn : 2 ≤ n) (hn : n ≤ 2^61182) (even : Even n) (b : Bool)
    (anti : b = true → Anti w ∧ Anti x)
    (bd : Interior w) (odd : OddAt x) (eq : Agrees (naturalTable n k) w x)
    (pass : Meets (readTable b n k) Q w x) :
    ∃ y : Fin n → ℤ, Signs n (extendFin y) ∧ (b = true → Signed n (-1) (extendFin y)) ∧
      ∀ j, reading (naturalTable n k) y j = reading (naturalTable n k) x j := by
  have pq : 0 < Q := lt_of_lt_of_le (by decide : 0 < 2) e.two
  cases b with
  | false =>
    change Meets (naturalTable n k) Q w x at pass
    obtain ⟨y,z⟩ := (pass.valid pq bd).hit p h e bd odd eq (e.whole h pn hn)
    refine ⟨y,?_,by simp,z.total⟩
    intro i hi
    rw [extendFin,dif_pos hi]
    exact z.sign _
  | true =>
    obtain ⟨m,rfl⟩ := even
    obtain ⟨l,r⟩ := anti rfl
    change Meets (totalV (-1) (naturalTable (m+m) k)) Q w x at pass
    obtain ⟨y,z⟩ := (pass.half pq bd l r).hit p h e
      (fun i => bd (leftOf i)) (fun i => odd (leftOf i))
      (half_agreement eq l r) (e.folded h pn hn)
    refine ⟨doubled (-1) y,doubled_signs (Or.inr rfl) z.sign,
      fun _ => doubled_signed (Or.inr rfl) y,?_⟩
    intro j
    rw [reading_half,z.total,←reading_half,r.front_eq]

theorem ready_read (x : Fin n → ℤ) (j : Fin k) :
    reading (naturalTable n k) x j = Reflection.moment n (extendFin x) j.val := by
  rw [Reflection.moment,← Fin.sum_univ_eq_sum_range]
  simp [reading,naturalTable,extendFin]

theorem exact_transfer {y : Fin n → ℤ} (e : Exact n r (extendFin x))
    (h : ∀ i, reading (naturalTable n (r+1)) y i = reading (naturalTable n (r+1)) x i) :
    Exact n r (extendFin y) := by
  have g (i) (hi : i ≤ r) : Reflection.moment n (extendFin y) i = Reflection.moment n (extendFin x) i :=
    (ready_read (k:=r+1) y ⟨i,by omega⟩).symm.trans ((h _).trans (ready_read x _))
  exact ⟨fun i hi => (g i hi.le).trans (e.1 i hi),fun t => e.2 ((g r le_rfl).symm.trans t)⟩

end Criteria

end
end Shortest.Frequency
