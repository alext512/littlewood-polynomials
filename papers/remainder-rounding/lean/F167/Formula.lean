import F167.Polynomials

/-! The integer ceiling and finite products agree with the logarithm and all-neighbor formulas in §2. -/
namespace F167
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {m : ℕ → ℕ} {n D s r : ℕ}

theorem bits_log (hr : 1 ≤ r) (hn : 0 < n) :
    bits r n = ⌈Real.logb 2 ((1000*n*r*capC r n:ℕ):ℝ)⌉₊ := by
  have hc := cap_pos hr n
  have hh (w : ℕ) :
      bits r n ≤ w ↔ ⌈Real.logb 2 ((1000*n*r*capC r n:ℕ):ℝ)⌉₊ ≤ w := by
    rw [bits_spec,Nat.ceil_le,Real.logb_le_iff_le_rpow (by norm_num) (by positivity),
      Real.rpow_natCast]
    norm_cast
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

/-- Exactly the active neighbors in the finite formula, up to factors with exponent zero. -/
def neighbor (s t : ℕ) : Prop :=
  0 < t ∧ s ≠ t ∧ ((s ∣ t ∧ IsPrimePow (t/s)) ∨ (t ∣ s ∧ IsPrimePow (s/t)))

theorem factor_off (m : ℕ → ℕ) (hs : 0 < s) {t : ℕ} (ht : 0 < t)
    (hn : ¬neighbor s t) : factor m s t = 1 := by
  by_cases he : s = t
  · subst t
    exact diagonal_factor m hs
  exact factor_one m s t (fun h => hn ⟨ht,he,Or.inl h⟩) (fun h => hn ⟨ht,he,Or.inr h⟩)

/-- The finite product through D includes exactly every nonunit factor of (3). -/
theorem price_formula (hc : Supported m D) (hs : 0 < s) (n : ℕ) :
    priceAt m n D s =
    (s:ℝ)^(m s+1) * (6 * max (1:ℝ) (m s) / n)^(m s) *
      ∏ᶠ t : ℕ, if neighbor s t then
        (primeRatio s t:ℝ)^⌈(m t : ℝ) * min 1 ((t.totient:ℝ) / s.totient)⌉₊
        else 1 := by
  have he (t : ℕ) : (factor m s t:ℝ) =
      (primeRatio s t:ℝ)^⌈(m t : ℝ) * min 1 ((t.totient:ℝ) / s.totient)⌉₊ := by
    rw [factor,Nat.cast_pow]
  simp_rw [← he]
  rw [priceAt,finprod_eq_prod_of_mulSupport_subset (s:=Icc 1 D)]
  · congr 1
    apply prod_congr rfl
    intro t ht
    split_ifs with h
    · rfl
    rw [factor_off m hs (mem_Icc.mp ht).1 h,Nat.cast_one]
  · intro t ht
    have hu := Function.mem_mulSupport.mp ht
    by_cases h : neighbor s t
    · apply mem_Icc.mpr
      refine ⟨h.1,le_of_not_gt fun hg => hu ?_⟩
      simp only [if_pos h,inactive_factor (hc t hg),Nat.cast_one]
    exact False.elim (hu (if_neg h))

theorem amplitude_spec (m : ℕ → ℕ) (n D : ℕ) (x : ℝ) :
    amplitude m n D ≤ x ↔ 1 ≤ x ∧ ∀ s ∈ Icc 1 D, priceAt m n D s ≤ x := by
  constructor
  · intro h
    exact ⟨(one_amp _ _ _).trans h,fun s hs => (le_amp hs m n).trans h⟩
  rintro ⟨h,h'⟩
  rw [amplitude,max'_le_iff]
  intro y hy
  rcases mem_insert.mp hy with rfl|ht
  · exact h
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  exact h' s hs

end
end F167
