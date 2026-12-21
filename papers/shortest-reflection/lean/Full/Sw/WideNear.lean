import Sw.WideTiny

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Wide
open Real Symmetry

variable {n k r d j m q Q : ℕ} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
    {x y z : ℝ}

set_option exponentiation.threshold 6000000

theorem spectral (lo : 725000 ≤ k) (hi : k ≤ 1028812880431) (pn : 2^5703028 ≤ n)
    (p : Repeats 923521 c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2)
    (sub : bad ⊆ range n) (low : 2^299*bad.card ≤ n)
    (allowed : surplus n u bad ≤ 8200*cost n k) :
    (∀ i < n, |u i| ≤ √(limit n)) ∧
    ∃ U : Seq ℝ, (∀ i < n, U i = u i) ∧ act (frame31.complete k) U = 0 := by
  have t := large_survey lo hi pn
  have count : 32*(2^88)^3*bad.card ≤ n :=
    le_trans (Nat.mul_le_mul_right _ (by decide)) low
  refine ⟨?_,(t.near (by decide) (by decide : 923521 ∣ frame31.Q) p f near sub count
    (allowed.trans (paid hi t.length_two))).2⟩
  obtain ⟨A,b⟩ := blade_exists k 923521 (by decide) (by decide) t.degree
  have pos : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide) t.length_two)
  have f1 := (charge hi t.length_two).2.2.le
  apply off_small b p f near ((by decide : 4*2^88 ≤ 12*(2^88)^4).trans t.wide)
    sub count (allowed.trans f1) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (proper _),limit,mul_div_cancel₀ _ pos.ne']
  push_cast
  exact le_of_eq (by ring)

theorem paper_73 (pn : 2^5703028 ≤ n) (h : |x| ≤ √(limit n)) :
    x^2 ≤ limit n ∧ limit n < exp (-3952000) := by
  have s := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,Real.sq_sqrt (proper n)] at s
  exact ⟨s,paper_73_upper pn⟩

end Wide

end
end Shortest.Frequency
