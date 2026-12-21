import Arithmetic.ListEstimates
import Arithmetic.Readout

/-! Dimension of the remainder system including the extra moment at
one. The bound is uniform on every sublist of the enlarged list. -/
namespace Arithmetic
open Filter Finset Polynomial
noncomputable section

def rowCount (m k : ℕ) (s : Finset ℕ) :=
  k + 1 + ∑ d ∈ s, (mult m k d+1)*d.totient

variable {m k : ℕ} {a : ℝ} {s : Finset ℕ}

theorem table_dimension (hs : Roster m k s) :
    (tablePoly (orderPoly m k) (listPoly s)).natDegree = rowCount m k s := by
  have hm : (X-1:ℤ[X]).Monic := by simpa using monic_X_sub_C (1:ℤ)
  have he : (X-1:ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℤ)
  have hp : (productPoly m k s).Monic := monic_prod_of_monic _ _ fun d _ =>
    (cyclotomic.monic d ℤ).pow _
  change ((X-1)*pad m k s).natDegree = _
  rw [hs.factorization,natDegree_mul hm.ne_zero ((hm.pow _).mul hp).ne_zero,
    natDegree_mul (hm.pow _).ne_zero hp.ne_zero,natDegree_pow,he,mul_one,← add_assoc,
    add_comm 1 k,productPoly,natDegree_prod_of_monic _ _
      (fun d _ => (cyclotomic.monic d ℤ).pow _)]
  simp only [rowCount,natDegree_pow,natDegree_cyclotomic]

theorem extra_card (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (s.card:ℝ) ≤ scale m^2 := by
  have he : s ⊆ Icc 1 ⌊scale m^2⌋₊ := fun d hd =>
    mem_Icc.mpr ⟨(powers_primePow (hs hd)).pos,Nat.le_floor (extra_square hm hk (hs hd)).le⟩
  have hh : s.card ≤ ⌊scale m^2⌋₊ := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card he
  exact (by exact_mod_cast hh : (s.card:ℝ) ≤ ⌊scale m^2⌋₊).trans (Nat.floor_le (sq_nonneg _))

theorem rows_fifth (hm : Regular m) (hk : k ≤ cap m) (hs : s ⊆ extra m k) :
    (rowCount m k s:ℝ) ≤ 42 * scale m^5 := by
  have hx : 1 ≤ scale m := by linarith [hm.scale_large]
  have hs0 : 0 ≤ scale m := zero_le_one.trans hx
  have h1 : (k:ℝ)+1 ≤ 9 * scale m^5 := by
    linarith only [cap_scale hm.ge hk,pow_le_pow_right₀ hx (by decide : 2 ≤ 5),one_le_pow₀ (n := 2) hx]
  rw [rowCount,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  have h2 : (∑ d ∈ s, (↑((mult m k d+1)*d.totient:ℕ):ℝ)) ≤ 33 * scale m^5 := by
    calc
      _ ≤ ∑ _d ∈ s, 33 * scale m * scale m^2 := by
        apply sum_le_sum
        intro d hd
        rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        exact mul_le_mul (mult_linear hm hk (powers_primePow (hs hd)))
          ((by exact_mod_cast Nat.totient_le d : (d.totient:ℝ) ≤ d).trans
            (extra_square hm hk (hs hd)).le) (by positivity) (by positivity)
      _ = (s.card:ℝ)*(33 * scale m * scale m^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ scale m^2 * (33 * scale m * scale m^2) :=
        mul_le_mul_of_nonneg_right (extra_card hm hk hs) (by positivity)
      _ = _ := by ring
  linarith only [h1,h2]

theorem retained_dimension :
    ∀ᶠ m : ℕ in atTop, ∀ k, 0 < k → k ≤ cap m → ∀ a, Allowed m a →
      ((tablePoly (orderPoly m k) (listPoly (retained m k a))).natDegree:ℝ)
        ≤ 42 * scale m^5 := by
  filter_upwards [regular_eventually] with m hm
  intro k hk0 hk a ha
  have hr := ordinary_roster hm.room hk0 hk ha.1 (ha.2.trans (by norm_num))
  rw [table_dimension hr]
  exact rows_fifth hm hk hr.sub

end
end Arithmetic
