import Sw.SpanCols

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Symmetry
variable {s : Frame} {n m k G r d q L : ℕ} {u v w : Biased.Bias n}
  {x y g : Fin n → ℤ} {V : Biased.Table n d} {a : Biased.Mode d L}
  {z : Seq ℝ} {A : ℤ[X]} {bad : Finset ℕ}

theorem Survey.finance (t : Survey s k n G) (a : Aligned s k n z A)
    (w : Available n z bad) (b : InSpan k s.Q v)
    (decomp : ∀ i, u i = v i + (g i:ℝ)) (near : ∀ i, |u i| ≤ 1/2)
    (price : Biased.energy (traceAt z n) u ≤ 2*gross n) :
    (∀ i, |u i| ≤ fine G n) ∧ ∑ i, traceAt z n i*u i = ∑ i, (valuesOf A n i:ℝ)*u i := by
  obtain ⟨f,c,h,p,l⟩ := b
  let G' : Seq ℤ := fun j => if hj : j < n then g ⟨j,hj⟩ else 0
  let U := f + c + liftZ G'
  have e (i : Fin n) : u i = U i.val := by
    rw [decomp,l]
    simp [U,liftZ,G']
  have x : Plain k (U - liftZ G' - c) := by
    rw [show U - liftZ G' - c = f by unfold U; rw [add_sub_cancel_right,add_sub_cancel_right]]
    exact h
  have y : ∀ i < n, |U i| ≤ 1/2 := by
    intro i hi
    have g := near ⟨i,hi⟩
    rw [e] at g
    exact g
  have r : energyAt n z U ≤ 2*gross n := by
    rw [energyAt,←Fin.sum_univ_eq_sum_range]
    simp only [Biased.energy,traceAt,e] at price
    exact price
  obtain ⟨small,dot⟩ := t.realize a w s.qpos (dvd_refl _) p x y r
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at dot
  simp only [e]
  exact ⟨fun i => small _ i.isLt,dot⟩

theorem Columns.agreement (h : Columns k s.Q V) (pk : 0 < k)
    (p : Aligned s k n z A) : Agrees V (traceAt z n) (valuesOf A n) := by
  intro i
  rw [(h i).pair pk p,reading]
  push_cast
  rfl

theorem Columns.pass (h : Columns k s.Q V) (t : Survey s k n G)
    (p : Aligned s k n z A) (w : Available n z bad) (L : ℕ) :
    PassMode V (traceAt z n) (valuesOf A n) n G L := by
  intro a e
  exact t.finance p w (h.wave a) (g:=rowRound V L a) (fun _ => rfl) (frac_near V a)
    (e.trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (lg_pos _)) (by norm_num)))

theorem Columns.deliver (h : Columns k s.Q V) (t : Survey s k n G)
    (p : Aligned s k n z A) (w : Available n z bad) (o : Parity n A)
    (pd : 0 < d) (pL : 2 ≤ L)
    (le : ∀ i, 2*∑ j, |V j i| < (L:ℤ))
    (cost : (d:ℝ)*Real.log L ≤ gross n) :
    ∃ y, Reached V (traceAt z n) (valuesOf A n) y :=
  t.deliver (fun i => w.bd _ i.isLt) (fun i => o.sign _ i.isLt)
    (h.agreement t.first p) pd pL le cost (h.pass t p w L)

end
end Shortest.Frequency
