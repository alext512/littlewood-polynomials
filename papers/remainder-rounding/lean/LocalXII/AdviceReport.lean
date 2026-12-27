import LocalXII.AdviceEnvelope

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Advice
open SignReserve Spec Resources
variable {n d k u v b w a c i j : ℕ} {L G : ℤ[X]} {mode : Option ℤ}

def program (Q : Query) (F : DetZ) (n k : ℕ) (mode : Option ℤ) (t : Tape w) :=
  if accept k t then Reader.test Q F n k mode (decode t) else none

def Report (n k : ℕ) (mode : Option ℤ) (t : Tape w) (cash bound : ℕ) :=
  let L := decode t
  Reader.Returns n k mode L ∧
  (∀ (Q : Query) (F : DetZ), ExactQuery Q → ExactDet F →
    program Q F n k mode t = some (Reader.evaluate refQuery refDet n k mode L)) ∧
  (∀ i ≤ w, ∀ j : Fin (k+1), (scan k t i).row j ≤ 2^w ∧
    |(scan k t i).col j| ≤ (2:ℤ)^w) ∧
  (scan k t w).charge + (k+1)+1 = steps k w ∧
  ∃ q, PairLedger n k mode L q ∧ cash + steps k w + q ≤ bound

theorem certify {t : Tape w} (yes : accept k t = true)
    (r : Reader.Returns n k mode (decode t)) (p : PairLedger n k mode (decode t) a)
    (total : c + steps k w + a ≤ b) : Report n k mode t c b := by
  refine ⟨r,?_,?_,cost k t w,⟨a,p,total⟩⟩
  · intro Q F cq cf
    rw [program,if_pos yes]
    exact (r.2 Q F cq cf).1
  · intro i hi j
    exact ⟨(size k t i j).1.trans (Nat.pow_le_pow_right (by decide) hi),
      (size k t i j).2.trans (pow_le_pow_right₀ (by norm_num) hi)⟩

theorem malformed (t : Tape w) (bad : ¬ Relation (decode t) (k+1)) (Q : Query) (F : DetZ) :
    program Q F n k mode t = none :=
  if_neg (mt (accept_iff k t).mp bad)

end Advice

end
end LocalXII
