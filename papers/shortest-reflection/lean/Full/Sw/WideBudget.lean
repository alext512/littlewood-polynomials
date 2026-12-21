import Sw.WideNear
import Sw.Spectrum
import Sw.SpanMode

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

structure Interior (n : ℕ) (w : Seq ℝ) (bad : Finset ℕ) : Prop where
  bd : ∀ i < n, |w i| ≤ 1
  room : ∀ i < n, i ∉ bad → |w i| ≤ 999/1000
  sub : bad ⊆ range n
  sparse : 2^299*bad.card ≤ n

theorem Interior.pay (s : Interior n w bad) (e : energyAt n w u ≤ 8*cost n k) :
    surplus n u bad ≤ 8200*cost n k := by
  have item (i : ℕ) (hi : i ∈ range n \ bad) :
      u i^2 ≤ 1025*(Biased.variance (w i)*u i^2) := by
    obtain ⟨l,r⟩ := mem_sdiff.mp hi
    have q := s.room i (mem_range.mp l) r
    have b := pow_le_pow_left₀ (abs_nonneg _) q 2
    rw [sq_abs] at b
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) (by unfold Biased.variance; linarith only [b])
  have paid : (∑ i ∈ range n \ bad, Biased.variance (w i)*u i^2) ≤ energyAt n w u :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun i hi _ =>
      mul_nonneg (Biased.var_nonneg (s.bd _ (mem_range.mp hi))) (sq_nonneg _)
  apply (sum_le_sum item).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (paid.trans e) (by norm_num : (0:ℝ) ≤ 1025)).trans
    (by exact le_of_eq (by ring))

theorem Interior.bounded (s : Interior n w bad) : Biased.bounded (traceAt w n) :=
  fun i => s.bd _ i.isLt

def InList (k : ℕ) (u : Biased.Bias n) : Prop :=
  (fun i => (u i:ℂ)) ∈ Submodule.span ℂ ((Spectrum.restrict n) ''
    Spectrum.sources frame31 k frame31.count)

end Wide

end
end Shortest.Frequency
