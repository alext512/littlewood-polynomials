import XII.Separated
import XII.PolynomialMargin
import XII.PeriodScale

/-! Theorem 2 of the first edition, including the even subsequence, both choices of D and s = 6. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q p q a b : ℕ} {γ : ℝ}

/-- The precise least lattice point, unrounded target order and both deletions.
The integral formulas for the parameters are in GridData. -/
structure TheoremTwo (P Q : ℕ) (γ : ℝ) : Prop where
  parameters : ∀ r : ℕ, (demand Q r:ℝ) = Q.totient*((r:ℝ)+1/2)*r^2 ∧
    horizon r = ⌊(r:ℝ)^((3:ℝ)/2)⌋₊ ∧ floorLength Q r ≤ sites P Q r ∧
    spacing P Q r ∣ sites P Q r ∧
      ∀ n : ℕ, floorLength Q r ≤ n → spacing P Q r ∣ n → sites P Q r ≤ n
  length : Tendsto (fun r => Real.log (sites P Q r) - (r:ℝ)^2 * Real.log Q.minFac) atTop (𝓝 0)
  diverges : Tendsto (sites P Q) atTop atTop
  margin : ∀ R : ℝ[X][X], ∀ᶠ r : ℕ in atTop,
    |evalTwo R (demand Q r) (Real.log (sites P Q r))| / sites P Q r <
      tolerance (sites P Q r) r γ
  examples : ∀ᶠ r : ℕ in atTop, Even r →
    Examples P Q r (sites P Q r) (demand Q r) (tolerance (sites P Q r) r γ)

theorem Family.examples (h : Family P Q) (hg : 0 < γ) (hu : γ < 2 * rate P) :
    ∀ᶠ r : ℕ in atTop,
      Examples P Q r (sites P Q r) (demand Q r) (tolerance (sites P Q r) r γ) := by
  filter_upwards [h.largest hg,Frame.prices h (by norm_num : (0:ℝ)<1/4),
    Frame.uniform_space h hg,h.enough hg,h.gap hu] with r hl hp hs hm he
  obtain ⟨t,Z,hz⟩ := hl
  exact hz.toTuned.examples hp hs hm he

theorem theorem_two (h : Family P Q) (hg : 0 < γ) (hu : γ < 2 * rate P) :
    TheoremTwo P Q γ := by
  refine ⟨fun r => ?_,h.log_error,h.sites_top,h.every_polynomial hg,?_⟩
  · obtain ⟨h1,_,h2,h3⟩ := grid_spec P Q r
    exact ⟨h.k_eq r,horizon_floor r,h1,h2,h3⟩
  filter_upwards [h.examples hg hu] with r hr
  exact fun _ => hr

theorem power_family (hp : p.Prime) (hq : q.Prime) (he : p ≠ q) (ho : Odd q)
    (ha : 0 < a) (hb : 0 < b) : Family (p^a) (q^b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  exact ⟨⟨hp.isPrimePow.pow (Nat.succ_ne_zero _),hq.isPrimePow.pow (Nat.succ_ne_zero _),
    by rwa [minFac_pow_succ hp,minFac_pow_succ hq]⟩,by rwa [minFac_pow_succ hq]⟩

theorem theorem_two_powers (hp : p.Prime) (hq : q.Prime) (he : p ≠ q) (ho : Odd q)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ)
    (hu : γ < 2 * (Real.log p / (p^a).totient)) : TheoremTwo (p^a) (q^b) γ := by
  apply theorem_two (power_family hp hq he ho ha hb) hg
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rwa [rate,minFac_pow_succ hp]

theorem theorem_two_six (hg : 0 < γ) (hu : γ < 2 * Real.log 2) : TheoremTwo 2 3 γ := by
  apply theorem_two ⟨pair_six,by rw [Nat.prime_three.minFac_eq]; exact ⟨1,rfl⟩⟩ hg
  simpa only [rate,Nat.prime_two.minFac_eq,Nat.totient_prime Nat.prime_two,
    show (2:ℕ)-1=1 by decide,Nat.cast_one,div_one] using hu

end
end XII
