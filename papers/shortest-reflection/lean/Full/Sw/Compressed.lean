import Sw.HalfPrice

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {σ : ℤ} {A S : ℤ[X]} {z : Seq ℝ}
  {bad : Finset ℕ} {x y g : Fin m → ℤ}
  {w : Biased.Bias (m+m)} {u : Biased.Bias m}
  {V : Biased.Table (m+m) d} {a : Biased.Mode d L}

theorem compressed_agreement (sg : σ=1 ∨ σ= -1) (p : 0 < k)
    (col : Columns k s.Q (totalV σ V))
    (ok : SymInt m σ (valuesOf A (m+m))) (eq : Aligned s k (m+m) z A) :
    Agrees (halfV σ V) (avg σ (traceAt z (m+m))) (avgZ σ (valuesOf A (m+m))) := by
  intro i
  have h := col i
  rw [totalV_fn sg] at h
  have e := avg_equal ok (h.pair p eq)
  rw [e,reading]
  push_cast
  rfl

theorem compressed_pass (sg : σ=1 ∨ σ= -1)
    (t : Survey s k (m+m) G) (col : Columns k s.Q (totalV σ V))
    (ok : SymInt m σ (valuesOf A (m+m))) (eq : Aligned s k (m+m) z A)
    (h : Available (m+m) z bad) (L : ℕ) :
    PassMode (halfV σ V) (avg σ (traceAt z (m+m))) (avgZ σ (valuesOf A (m+m)))
      (m+m) G L := by
  intro a price
  obtain ⟨small,e⟩ := t.finance eq h (col.wave a)
    (g:=doubled σ (rowRound (halfV σ V) L a)) (doubled_frac sg V a)
    (doubled_near sg (frac_near _ _))
    ((avg_energy sg _ _).trans (mul_le_mul_of_nonneg_left price (by norm_num)))
  refine ⟨fun i => ?_,avg_equal ok e⟩
  simpa only [doubled_left] using small (leftOf i)

theorem Survey.compressed (t : Survey s k (m+m) G) (size : s.Q ≤ 2^25)
    (sg : σ=1 ∨ σ= -1) (p : Aligned s k (m+m) z A)
    (w : Available (m+m) z bad) (o : Parity (m+m) A) (ok : SymInt m σ (valuesOf A (m+m))) :
    ∃ y, Reached (halfV σ (Shortest.Frequency.joint (m+m) k s.Q)) (avg σ (traceAt z (m+m)))
      (avgZ σ (valuesOf A (m+m))) y := by
  let V := Shortest.Frequency.joint (m+m) k s.Q
  let L := (m+m)^(k+4)
  have col : Columns k s.Q (totalV σ V) :=
    mirror_columns (joint_columns _ _ _) (joint_back _ _ _) _
  have g : OddAt (valuesOf A (m+m)) := fun i => o.sign _ i.isLt
  have h := t.first
  have bd : Biased.bounded (traceAt z (m+m)) := fun i => w.bd _ i.isLt
  refine t.deliver (avg_bd sg bd) (ok.odd g) (compressed_agreement sg h col ok p)
    (by omega) (L:=L) (t.length_two.trans (Nat.le_self_pow (by omega) _))
    ?_ (t.total_cost _ size) (compressed_pass sg t col ok p w L)
  intro j
  have b : 0 ≤ ∑ i, |V i j| := sum_nonneg fun _ _ => abs_nonneg _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (half_cost sg V j)
    (by decide : (0:ℤ) ≤ 2))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (2:ℤ) ≤ 4) b)
    (cost_sum (joint_cost t.length_two k _) t.length_two j)

end
end Shortest.Frequency
