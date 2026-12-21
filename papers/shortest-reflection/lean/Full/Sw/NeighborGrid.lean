import Sw.NeighborSum

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
set_option exponentiation.threshold 6000000

/-- Retain the global integer extension as well as the real one. -/
theorem grid (s : Cut k q L A) (pk : 0 < k) (pq : 0 < q)
    (w : q ≤ L) (kl : k ≤ L) (wide : 12*L^4 ≤ n) (p : Repeats q c)
    (f : Plain k (u - liftZ g - c))
    (small : ∀ i < n, |u i| ≤ ((2:ℝ)^G)⁻¹)
    (tiny : (L:ℝ)*(2^G)⁻¹ < 1) :
    ∃ (U : Seq ℝ) (Z : Seq ℤ) (μ : ℕ → ℕ),
      (∀ i < n, U i = u i) ∧ (∀ i < n, Z i = g i) ∧
      Plain k (U - liftZ Z - c) ∧ Grid L k q n G (lift U) μ ∧
      act (fieldP (orders L) μ) U = 0 ∧ act (fieldP (orders L) μ) (liftZ Z) = 0 := by
  have pl := pq.trans_le w
  have x : L ≤ L^4 := Nat.le_self_pow (by decide) _
  have y : L^2 ≤ L^4 := Nat.pow_le_pow_right pl (by decide)
  have fit : L*(L+1)+L ≤ n := by rw [Nat.mul_add,mul_one,← pow_two]; omega
  obtain ⟨U,Z,m,e,j,ff,t,r,ic⟩ := make_full s pk pq w kl p f small (by positivity) tiny fit
  have fin : act (fieldP (orders L) m) U = 0 := by
    have z := t.1.kills
    rw [lift_op] at z
    funext j
    simpa [lift] using congrFun z j
  refine ⟨U,Z,m,e,j,ff,⟨t,ic,r,wide⟩,fin,?_⟩
  have div : fieldP (orders L) (base k q) ∣ fieldP (orders L) m :=
    prod_dvd_prod_of_dvd _ _ fun i hi => pow_dvd_pow _ (t.1.lower i hi)
  have h := mixed_zero ff p ((base_high k q pl).trans div) ((base_cycle pk pq w).trans div)
  exact (act_cast _ Z).trans (h.symm.trans fin)

end Neighbor

end
end Shortest.Frequency
