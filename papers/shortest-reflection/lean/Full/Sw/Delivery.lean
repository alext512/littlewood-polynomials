import Sw.Landing

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

open Biased
variable {s : Frame} {n m k G r d L : ℕ} {u w : Bias m}
  {x y g : Fin m → ℤ} {V : Table m d} {a : Mode d L}

def PassMode (V : Table m d) (w : Bias m) (x : Fin m → ℤ) (n G L : ℕ) :=
  ∀ a : Mode d L, Biased.energy w (frac V a) ≤ gross n →
    (∀ i, |frac V a i| ≤ fine G n) ∧
    ∑ i, w i*frac V a i = ∑ i, (x i:ℝ)*frac V a i

theorem Survey.landing (t : Survey s k n G) (bd : Biased.bounded w)
    (p : OddAt x) (q : Agrees V w x)
    (le : ∀ i, 2*∑ j, |V j i| < (L:ℤ))
    (h : (d:ℝ)*Real.log L ≤ gross n) (c : PassMode V w x n G L) :
    Biased.Test (raised V x) (headed w) (rowRound (raised V x) L) := by
  refine ⟨q.budget bd le,headed_bounded bd,frac_near (raised V x),?_⟩
  intro a e
  have E : Biased.energy (headed w) (frac (raised V x) a) ≤ gross n := e.trans h
  have z := E
  rw [frac_energy] at z
  obtain ⟨small,dot⟩ := c a z
  refine t.tested (headed_bounded bd) E ?_
    (odd_phase a p.headed (reading_zero V x) (headed_dot V a dot))
  intro i
  cases i using Fin.cases with
  | zero => right; simp [Biased.variance]
  | succ i => left; change |frac (raised V x) a _| ≤ _; rw [frac_succ]; exact small i

structure Reached (V : Table m d) (w : Bias m) (x y : Fin m → ℤ) : Prop where
  sign : ∀ i, y i=1 ∨ y i= -1
  total : ∀ i, reading V y i = reading V x i
  fixed : ∀ i, |w i|=1 → (y i:ℝ) = w i

theorem recover_row {z : Biased.Sample (m+1)} (hit : ZeroEvent (raised V x) z)
    (pos : 0 < Biased.weight (headed w) z) :
    Reached V w x (fun i => Biased.sign (z i.succ)) := by
  have a : Biased.sign (z 0) = 1 := by
    have e := forced_row pos 0 (by simp)
    rw [headed_zero] at e
    exact_mod_cast e
  refine ⟨fun i => by unfold Biased.sign; split <;> simp,?_,?_⟩
  · intro j
    have h := hit j
    rw [output,Fin.sum_univ_succ,a,raised_zero,one_mul] at h
    simp only [raised_succ] at h
    exact neg_add_eq_zero.mp h |>.symm
  intro i e
  simpa only [headed_succ] using forced_row pos i.succ (by rwa [headed_succ])

theorem Survey.deliver (t : Survey s k n G) (bd : Biased.bounded w)
    (p : OddAt x) (q : Agrees V w x)
    (pd : 0 < d) (pL : 2 ≤ L)
    (le : ∀ i, 2*∑ j, |V j i| < (L:ℤ))
    (h : (d:ℝ)*Real.log L ≤ gross n) (c : PassMode V w x n G L) :
    ∃ y, Reached V w x y := by
  obtain ⟨_,e,g⟩ := Biased.support pL pd (t.landing bd p q le h c)
  exact ⟨_,recover_row e g⟩

end
end Shortest.Frequency
