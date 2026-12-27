import XII.Identity
import XII.Dyadic
import XII.Factor

/-! Uniform estimates for the unrounded row and its rounded integer product. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k s t D P Q : ℕ} {A : ℝ} {m : ℕ → ℕ}

def total (n k s : ℕ) := bill (raised n k) (4*k) s

theorem Range.pay (h : Range n k) (hm : ∀ t, m t ≤ raised n k t)
    (D : ℕ) (hs : 0 < s) : Real.log (key m D s) ≤ total n k s + Real.log s :=
  (key_bound _ _ hs).trans (add_le_add (bill_bound hm h.support s _) le_rfl)

theorem Range.pay_F (h : Range n k) (D : ℕ) (hs : 0 < s) :
    Real.log (key (copies n k) D s) ≤ total n k s + Real.log s :=
  h.pay (copies_le_raised n k) D hs

theorem Range.total_pp (h : Range n k) (ha : Cheb A) (hs : IsPrimePow s) :
    total n k s ≤ score k s + 1 + 2*Real.log s + 4*level k +
      (8+8*A+2*Real.log s)*depth n k s := by
  have hh := (bill_split (raised n k) (4*k) hs.pos).trans
    (add_le_add (h.low_pp hs _) (h.up_pp ha hs (by have := h.pos; omega)))
  unfold total
  linarith [log_four h.pos,rate_short hs]

theorem Range.total_rough (h : Range n k) (ha : Cheb A) (hs : IsPrimePow s) :
    total n k s ≤ score k s + 1 + 2*Real.log s + 4*level k + (32+8*A)*ratioK n k := by
  have hu := mul_le_mul_of_nonneg_left (h.depth_le hs) ha.pos.le
  linarith [h.total_pp ha hs,h.depth_log hs]

theorem Range.total_mix (h : Range n k) (hp : Pair P Q) :
    total n k (P*Q) ≤ mix n k P Q + 2*Real.log (P*Q:ℕ) + 4*level k := by
  have hh := (bill_split (raised n k) (4*k) (Nat.mul_pos hp.left.pos hp.right.pos)).trans
    (add_le_add (h.low_pair hp _) (hp.up_bound n k (by have := h.pos; omega)))
  unfold total
  linarith [log_four h.pos]

theorem total_many (n k : ℕ) (hs : 0 < s) (he : s ≠ 1) (hp : ¬IsPrimePow s)
    (hu : ¬∃ P Q, Pair P Q ∧ s = P*Q) : total n k s ≤ Real.log s := by
  have hh := bill_split (raised n k) (4*k) hs
  rw [up_many n k hs he hp hu _,add_zero] at hh
  exact hh.trans (lower_many n k hs hp hu _)

/-- The literal integer product in B (3), with no occurrence of the derivative. -/
theorem key_scalar (n : ℕ) (hs : s ∈ Icc 1 (4*k)) :
    ScalarIn (cyclotomic s ℤ)
      (∏ t ∈ (Icc 1 (4*k)).erase s, cyclotomic t ℤ ^ copies n k t)
      (key (copies n k) (4*k) s) :=
  row_scalar _ hs

end
end XII
