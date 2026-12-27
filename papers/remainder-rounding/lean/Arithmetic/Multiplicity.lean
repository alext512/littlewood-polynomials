import Arithmetic.Taylor
import Mathlib.Data.Nat.Choose.Bounds

/-! The matching factorial on the necessity side of the test. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {m n d k r : ℕ} {u : Obstruction.Word} {Q : ℤ[X]}

theorem sum_choices (n r : ℕ) : ∑ j ∈ range n, j.choose r = n.choose (r+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem hasse_value (n : ℕ) (u : Obstruction.Word) (r : ℕ) (z : ℂ) :
    aeval z (hasseDeriv r (Obstruction.polynomial n u)) =
      ∑ j ∈ range n, (j.choose r : ℂ) * (u j : ℂ) * z^(j-r) := by
  simp only [Obstruction.polynomial,map_sum,C_mul_X_pow_eq_monomial,
    hasseDeriv_monomial,aeval_monomial,map_mul,map_natCast,algebraMap_int_eq,Int.coe_castRingHom]

theorem hasse_bound (hs : Obstruction.Signs n u) (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (hasseDeriv r (Obstruction.polynomial n u))‖ ≤ (n.choose (r+1) : ℝ) := by
  rw [hasse_value,← sum_choices,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hu : ‖(u j : ℂ)‖ = 1 := by
    rcases hs j (mem_range.mp hj) with h|h <;> simp [h]
  simp only [norm_mul,norm_pow,hu,hz,Complex.norm_natCast,one_pow,mul_one,le_refl]

theorem hasse_lt (hn : n ≤ 2 * block m) (hk : k ≤ 2 * block m)
    (hs : Obstruction.Signs n u) (hr : r < mult m k d) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖aeval z (hasseDeriv r (Obstruction.polynomial n u))‖ < Real.exp (score k d) := by
  refine (hasse_bound hs r hz).trans_lt ?_
  refine (Nat.choose_le_pow_div _ _).trans_lt ?_
  refine lt_of_le_of_lt ?_ (below_mult hk (Nat.succ_pos r) hr)
  unfold cost
  gcongr
  exact_mod_cast hn

/-- After removing the order at one, all required cyclotomic multiplicities remain. -/
theorem forced_power (hn : n ≤ 2 * block m) (hk : k ≤ 2 * block m)
    (hs : Obstruction.Signs n u) (he : Obstruction.polynomial n u = (X-1)^k * Q)
    (hd : IsPrimePow d) : cyclotomic d ℤ ^ mult m k d ∣ Q := by
  have h : ∀ r < mult m k d, cyclotomic d ℤ ∣ hasseDeriv r Q := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      by_contra hb
      obtain ⟨z,hz,hbound⟩ := large_conjugate hd k hb
      have low : ∀ i < r, aeval z (hasseDeriv i Q) = 0 := fun i hi =>
        (cyclo_dvd_iff hd.pos hz _).mp (ih i hi (hi.trans hr))
      have ht := hasse_lt hn hk hs hr (primitive_norm hd.pos hz)
      rw [he,hasse_mul_flat z _ _ low,_root_.map_pow,_root_.map_sub,
        aeval_X,map_one] at ht
      exact (not_lt_of_ge hbound) ht
  exact (cyclo_dvd_pow hd.pos Q).mpr fun _ hz r hr => (cyclo_dvd_iff hd.pos hz _).mp (h r hr)

theorem cyclo_prod_dvd (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ d ∈ s, cyclotomic d ℤ ^ f d ∣ Q) : ∏ d ∈ s, cyclotomic d ℤ ^ f d ∣ Q := by
  have hm : (∏ d ∈ s, cyclotomic d ℤ ^ f d).Monic :=
    monic_prod_of_monic _ _ fun d _ => (cyclotomic.monic d ℤ).pow _
  rw [← Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective hm,Polynomial.map_prod]
  simp_rw [Polynomial.map_pow,map_cyclotomic]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (cyclotomic.isCoprime_rat hij).pow
  · intro i hi
    have e := Polynomial.map_dvd (Int.castRingHom ℚ) (h i hi)
    rwa [Polynomial.map_pow,map_cyclotomic] at e

theorem orderPoly_dvd (hm : 0 < m) (hn : n ≤ 2 * block m) (hk : k ≤ 2 * block m)
    (hs : Obstruction.Signs n u) (ho : Obstruction.Order n u k) :
    orderPoly m k ∣ Obstruction.polynomial n u := by
  obtain ⟨Q,hQ⟩ := Symmetry.divisibility.mp ho
  rw [orderPoly_retained hm hk zero_lt_one le_rfl,hQ]
  exact mul_dvd_mul_left _ (cyclo_prod_dvd _ _ fun _ hd =>
    forced_power hn hk hs hQ (powers_primePow hd))

end
end Arithmetic
