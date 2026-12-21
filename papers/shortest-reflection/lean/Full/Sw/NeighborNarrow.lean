import Sw.NeighborGrid

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Neighbor
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {a : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {H : ℝ}

variable {A : ℤ[X]} {u c : Seq ℝ} {g : Seq ℤ} {bad : Finset ℕ}
set_option exponentiation.threshold 6000000

theorem paper_count : 1 + Short.bits 63 168781724 0 < 2^62 := by decide +kernel

theorem single_blade (h : k ≤ 168781724) :
    ∃ B, Cut k 1 (2^62) B ∧ ∀ i, -1 ≤ B.coeff i ∧ B.coeff i ≤ 1 := by
  obtain ⟨B,hc,e⟩ := Short.both (N:=2^62) (k:=168781724) (q:=1)
    (by decide) (by decide : 2^62 < 2^63) (by decide +kernel) (by decide)
  refine ⟨B,⟨hc.top,hc.unit,hc.width,hc.budget,(pow_dvd_pow _ h).trans hc.order,e,?_⟩,hc.height⟩
  intro i
  have := hc.height i
  omega

def limit19 (n : ℕ) := 4*((2:ℝ)^62)^3*2^82/n

theorem width19 (l : 2^61181 ≤ n) : 12*(2^62)^4 ≤ n :=
  le_trans (by decide : 12*(2^62)^4 ≤ 2^254)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 254 ≤ 61181)).trans l)

theorem upper19 (l : 2^61181 ≤ n) :
    limit19 n ≤ (((2:ℝ)^30400)⁻¹)^2 ∧ (((2:ℝ)^30400)⁻¹)^2 < Real.exp (-42000) := by
  have pn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide) (width19 l) : 0 < n)
  constructor
  · rw [limit19,div_le_iff₀ pn,mul_comm _ (n:ℝ)]
    apply le_trans _ (power_slack l)
    push_cast
    gcongr <;> norm_num
  have e := pow_lt_pow_left₀ sup_margin (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq (Real.exp _),← Real.exp_add,show -(21000:ℝ) + -21000 = -42000 by norm_num] at e
  exact e

theorem paper_19 (l : 2^61181 ≤ n) (hi : k ≤ 168781724)
    (f : Plain k (u - liftZ g)) (near : ∀ i < n, |u i| ≤ 1/2)
    (low : energy n u ≤ 2^82) :
    (∀ i < n, u i^2 ≤ limit19 n) ∧ limit19 n < Real.exp (-42000) := by
  refine ⟨?_,lt_of_le_of_lt (upper19 l).1 (upper19 l).2⟩
  obtain ⟨B,z,t⟩ := single_blade hi
  intro i i'
  have pn : (0:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i) i')
  have p : Repeats 1 (0 : Seq ℝ) := by intro j; rfl
  have a := Short.dispersion (g:=g) z t p (by rw [sub_zero]; exact f) near i'
    ((by decide : 4*2^62 ≤ 12*(2^62)^4).trans (width19 l))
  rw [limit19,le_div_iff₀ pn,mul_comm]
  apply a.trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left low (show 0 ≤ 4*((2:ℝ)^62)^3 by positivity)

end Neighbor

end
end Shortest.Frequency
