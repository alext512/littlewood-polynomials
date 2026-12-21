import Sw.WideBudget

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

variable {w : Seq ℝ} {Y : ℤ[X]} {u' v' : Biased.Bias n} {g' : Fin n → ℤ}
    {σ : ℤ} {V : Biased.Table n d} {a : Biased.Mode d Q}

theorem span (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ n)
    (s : Interior n w bad) (b : InSpan k 923521 v')
    (decomp : ∀ i, u' i = v' i + (g' i:ℝ)) (near : ∀ i, |u' i| ≤ 1/2)
    (price : Biased.energy (traceAt w n) u' ≤ 8*cost n k) :
    (∀ i, |u' i| ≤ √(limit n)) ∧ InList k u' ∧
    (∀ Y, Aligned frame31 k n w Y →
      ∑ i, u' i * (traceAt w n i - (valuesOf Y n i:ℝ)) = 0) := by
  obtain ⟨f,c,h,p,l⟩ := b
  let G' : Seq ℤ := fun j => if hj : j < n then g' ⟨j,hj⟩ else 0
  let U := f + c + liftZ G'
  have e (i : Fin n) : u' i = U i.val := by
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
  have r : energyAt n w U ≤ 8*cost n k := by
    rw [energyAt,←Fin.sum_univ_eq_sum_range]
    simp only [Biased.energy,traceAt,e] at price
    exact price
  obtain ⟨small,U',valid,kill⟩ := spectral lo hi pn p x y s.sub s.sparse (s.pay r)
  constructor
  · intro i
    rw [e]
    exact small _ i.isLt
  constructor
  · have u0 := Spectrum.finite_span (s:=frame31) (f:=frame31.count) (k:=k)
      (a:=U) (n:=n) ⟨U',valid,kill⟩
    simp only [InList,e]
    exact u0
  intro Y hy
  have dot := hy.on_range valid kill
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at dot
  simp only [e,sub_mul,sum_sub_distrib,sub_eq_zero,traceAt,valuesOf,mul_comm (U _)]
  exact dot

end Wide

end
end Shortest.Frequency
