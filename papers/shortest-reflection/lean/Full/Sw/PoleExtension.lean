import Sw.PoleSummary

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Poles
open Symmetry Spectrum

variable {L n k q d e p i j b t G D h : ℕ} {u v a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z w : ℂ} {P Q : ℂ[X]} {A B F T : ℤ[X]} {H : ℝ}

variable {x c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
set_option exponentiation.threshold 6000000

theorem integral_lift (t : Neighbor.Grid L k q n G (lift x) μ)
    (lo : 0 < k) (pq : 0 < q) (w : q ≤ L) (p : Repeats q c)
    (f : Plain k (x-liftZ g-c)) :
    ∃ a r, Expansion L k q n G μ (lift x) (lift (liftZ g)) a r := by
  apply prepare t
  · have eq := mixed_zero f p (base_high k q (pq.trans_le w)) (base_cycle lo pq w)
    have g' : act (fieldP (orders L) (base k q)) (liftZ g) =
        liftZ (act (fieldP (orders L) (base k q)) g) := act_cast _ _
    rw [act_minus,lift_op,lift_op,eq,g',sub_self]
  intro j
  exact ⟨_,Complex.ofReal_intCast _⟩

theorem narrow_expansion (l : 2^61181 ≤ n) (lo : 0 < k) (hi : k ≤ 168781724)
    (f : Plain k (x - liftZ g)) (near : ∀ i < n, |x i| ≤ 1/2)
    (low : energy n x ≤ 2^82) :
    ∃ (U : Seq ℝ) (Z : Seq ℤ) (μ : ℕ → ℕ) (a r : Family),
      (∀ i < n, U i = x i) ∧ (∀ i < n, Z i = g i) ∧ Plain k (U - liftZ Z) ∧
      Expansion (2^62) k 1 n 30400 μ (lift U) (lift (liftZ Z)) a r := by
  obtain ⟨U,Z,m,e,h,p,t,_⟩ := Neighbor.narrow l lo hi f near low
  obtain ⟨a,r,j⟩ := integral_lift (g:=Z) t lo (by decide) (by decide)
    (show Repeats 1 (0:Seq ℝ) by intro j; rfl) (by rwa [sub_zero])
  exact ⟨U,Z,m,a,r,e,h,p,j⟩

theorem wide_expansion (l : 2^5703028 ≤ n) (lo : 725000 ≤ k) (hi : k ≤ 1028812880431)
    (p : Repeats 923521 c) (f : Plain k (x-liftZ g-c))
    (near : ∀ i < n, |x i| ≤ 1/2) (sub : bad ⊆ range n)
    (low : 2^299*bad.card ≤ n) (allowed : surplus n x bad ≤ 2^96 * Real.log n) :
    ∃ (U : Seq ℝ) (Z : Seq ℤ) (μ : ℕ → ℕ) (a r : Family),
      (∀ i < n, U i = x i) ∧ (∀ i < n, Z i = g i) ∧ Plain k (U - liftZ Z - c) ∧
      Expansion (2^88) k 923521 n 2851000 μ (lift U) (lift (liftZ Z)) a r := by
  obtain ⟨U,Z,m,e,h,z,t,_⟩ := Neighbor.wide l lo hi p f near sub low allowed
  obtain ⟨a,r,j⟩ := integral_lift t (lt_of_lt_of_le (by decide) lo) (by decide) (by decide) p z
  exact ⟨U,Z,m,a,r,e,h,z,j⟩

end Poles

end
end Shortest.Frequency
