import Sw.NeighborNarrow

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
set_option exponentiation.threshold 6000000

theorem narrow (l : 2^61181 ≤ n) (lo : 0 < k) (hi : k ≤ 168781724)
    (f : Plain k (u - liftZ g)) (near : ∀ i < n, |u i| ≤ 1/2)
    (low : energy n u ≤ 2^82) :
    ∃ (U : Seq ℝ) (Z : Seq ℤ) (μ : ℕ → ℕ),
      (∀ i < n, U i = u i) ∧ (∀ i < n, Z i = g i) ∧
      Plain k (U - liftZ Z) ∧ Grid (2^62) k 1 n 30400 (lift U) μ ∧
      act (fieldP (orders (2^62)) μ) U = 0 ∧ act (fieldP (orders (2^62)) μ) (liftZ Z) = 0 := by
  obtain ⟨B,h,_⟩ := single_blade hi
  have sm (i) (hi' : i < n) : |u i| ≤ ((2:ℝ)^30400)⁻¹ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact ((paper_19 l hi f near low).1 i hi').trans (upper19 l).1
  have p : Repeats 1 (0 : Seq ℝ) := by intro j; rfl
  have small : (2:ℕ)^62 < 2^30400 := Nat.pow_lt_pow_right (by decide) (by decide)
  simpa only [sub_zero] using grid (g:=g) h lo (by decide) (by decide) (hi.trans (by decide))
    (width19 l) p (by rw [sub_zero]; exact f) sm (inverse_tiny small)

theorem wide (l : 2^5703028 ≤ n) (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (p : Repeats 923521 c) (f : Plain k (u - liftZ g - c))
    (near : ∀ i < n, |u i| ≤ 1/2) (sub : bad ⊆ range n)
    (low : 2^299*bad.card ≤ n) (allowed : surplus n u bad ≤ 2^96 * Real.log n) :
    ∃ (U : Seq ℝ) (Z : Seq ℤ) (μ : ℕ → ℕ),
      (∀ i < n, U i = u i) ∧ (∀ i < n, Z i = g i) ∧
      Plain k (U - liftZ Z - c) ∧ Grid (2^88) k 923521 n 2851000 (lift U) μ ∧
      act (fieldP (orders (2^88)) μ) U = 0 ∧ act (fieldP (orders (2^88)) μ) (liftZ Z) = 0 := by
  have t := large_survey lo hi l
  obtain ⟨A,h,_⟩ := Short.joint_blade hi
  have price := fine_cost t.lower t.upper t.length t.positive
  have pos := t.positive
  have fee : surplus n u bad ≤ account n :=
    allowed.trans (mul_le_mul (by norm_num : (2:ℝ)^96 ≤ 2^100)
      (Wide.dyadic n).2 (Real.log_natCast_nonneg n) (by positivity))
  have small := off_small h p f near ((by decide : 4*2^88 ≤ 12*(2^88)^4).trans t.wide) sub
    ((Nat.mul_le_mul_right _ (by decide : 32*(2^88)^3 ≤ 2^299)).trans low) fee
    (by unfold fine; positivity) price
  exact grid h t.first (by decide) (by decide) (hi.trans (by decide)) t.wide p f
    (fun i l => (small i l).trans t.small) t.tiny

end Neighbor

end
end Shortest.Frequency
