import Arithmetic.Deep
import Arithmetic.Prolong

/-! Small modes are uniformly tiny on the entire grid. Their integral
correction extends to a sequence killed by every short dilation. -/
namespace Arithmetic
open Finset Polynomial
open Symmetry (act liftZ)
noncomputable section

variable {m n k : ℕ} {a : ℝ} {u : ℕ → ℝ} {g : ℕ → ℤ}

structure CloseRow (m n k : ℕ) (a : ℝ) (u : ℕ → ℝ) (g : ℕ → ℤ) : Prop where
  grid : InBlock m n
  positive : 0 < k
  bound : k ≤ cap m
  level : Allowed m a
  recur : Recurs n ((basePoly m k a).map toReal) (u-liftZ g)
  near : ∀ i < n, |u i| ≤ 1/2
  energy : (∑ i ∈ range n, (u i)^2) ≤ 2 * (energyBound m/(delta m a / 2))

theorem base_monic (h : Room m) (hk : k ≤ cap m) (ha : Allowed m a) :
    (basePoly m k a).Monic := by
  rw [← layers_base h hk ha le_rfl]
  exact layers_monic _ _

theorem base_reverse (h : Room m) (hk : k ≤ cap m) (a : ℝ) :
    (basePoly m k a).reverse = C ((-1:ℤ)^(k+1)) * basePoly m k a := by
  have := h.1
  exact table_reciprocal (reverse_order (by omega) ((h.order_le hk).trans (by omega)))
    (reverse_list _ (fun i hi => powers_primePow hi))

theorem CloseRow.small (h : CloseRow m n k a u g) (hm : Deep m) :
    ∀ x < n, |u x| ≤ spread m := by
  obtain ⟨A,hA⟩ := find_tiny hm.room h.bound h.level
  have he := hm.stride_cost
  have hs : spread m < 1/2 :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (by simp : (1:ℝ) ≤ (depth m:ℝ)+1)).trans_lt hm.spread_cost
  exact fun x hx => (hA.uniform h.recur (base_monic hm.room h.bound h.level)
    (base_reverse hm.room h.bound a) h.near (steps_le n m)
    (Real.exp_pos _).le (he.trans_lt hs) (hm.stride_energy h.grid h.level h.energy) x hx).trans he

theorem CloseRow.extension (h : CloseRow m n k a u g) (hm : Deep m) :
    ∃ (A : ℤ[X]) (G : ℕ → ℤ), Tiny (basePoly m k a) A (depth m) ∧
      (∀ i < n, G i = g i) ∧ act A G = 0 ∧
      ∀ b ≤ depth m+1, act (expand ℤ b A) G = 0 := by
  obtain ⟨A,hA⟩ := find_tiny hm.room h.bound h.level
  obtain ⟨G,he,hg,hs⟩ := hA.prolong h.recur (h.small hm) (Real.exp_pos _).le
    (hm.spread_cost.trans (by norm_num)) (hm.grid h.grid)
  exact ⟨A,G,hA,he,hg,hs⟩

end
end Arithmetic
