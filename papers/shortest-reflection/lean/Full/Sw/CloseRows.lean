import Sw.Spectrum
import Sw.HalfRows
import Sw.BasicTable

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
namespace Criteria

variable {n m k Q d L r : ℕ} {u w : Biased.Bias n} {x g : Fin n → ℤ}
  {V : Biased.Table n k}

def angular (V : Biased.Table n k) (a : Biased.Mode k Q) (i : Fin n) : ℝ :=
  (1/(Q:ℝ)) * ∑ j : Fin k, ((a j).val:ℝ)*(V i j:ℝ)

def center (x : ℝ) : ℝ := x - ⌊x+1/2⌋

def angles (V : Biased.Table n k) (a : Biased.Mode k Q) : Biased.Bias n :=
  fun i => center (angular V a i)

def Close (u : Biased.Bias n) : Prop := ∑ i, u i ^ 2 ≤ 2^82

def readTable (anti : Bool) (n k : ℕ) :=
  if anti then totalV (-1) (naturalTable n k) else naturalTable n k

theorem read_columns (anti : Bool) (n k : ℕ) : Columns k 1 (readTable anti n k) := by
  have a : Columns k 1 (naturalTable n k) := by
    intro j
    simp only [naturalTable,Int.cast_pow,Int.cast_natCast]
    exact InSpan.plain (f:=fun i => (i:ℝ)^j.val) (power_order j.isLt)
  have b : Columns k 1 (backwards (naturalTable n k)) := by
    intro j
    have e (i : Fin n) : ((i.rev.val:ℕ):ℝ) = ((n-1:ℕ):ℝ) - i.val := by
      rw [rev_val,Nat.cast_sub (by omega)]
    simp only [backwards,naturalTable,Int.cast_pow,Int.cast_natCast,e]
    exact InSpan.plain (power_left _ j.isLt)
  unfold readTable
  split
  · exact mirror_columns a b _
  exact a

theorem angular_mem (a : Biased.Mode k Q) (t : Columns k 1 V) :
    InSpan k 1 (angular V a) :=
  (InSpan.sum (t:=fun j i => ((a j).val:ℝ)*(V i j:ℝ)) univ
    (fun j _ => (t j).scale _)).scale _

theorem centered (y : ℝ) : -1/2 ≤ center y ∧ center y < 1/2 := by
  have p := Int.floor_le (y+1/2)
  have q := Int.lt_floor_add_one (y+1/2)
  unfold center
  constructor <;> linarith

theorem extends_plain (a : Biased.Mode k Q) (t : Columns k 1 V) (pk : 0 < k) :
    ∃ (U : Seq ℝ) (g : Seq ℤ), Plain k (U - liftZ g) ∧
      ∀ i : Fin n, angles V a i = U i.val := by
  obtain ⟨f,c,h,p,l⟩ := angular_mem a t
  let g : Seq ℤ := fun i => -⌊f i+c i+1/2⌋
  refine ⟨f+c+liftZ g,g,?_,?_⟩
  · rw [add_sub_cancel_right,Plain,act_plus,show act (delta 1 ^ k) f = 0 from h,
      act_kill (dvd_pow_self _ pk.ne') (repeats_iff.mp p),add_zero]
  · intro i
    simp [angles,center,l,sub_eq_add_neg,liftZ,g]

end Criteria

end
end Shortest.Frequency
