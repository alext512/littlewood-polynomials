import XII.Targets
import Arithmetic.Multiplicity

/-! The actual Taylor coefficients of a single common real representative control the integral lift. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {n k d j : ℕ} {c : ℝ} {H : ℤ[X]} {W : ℝ[X]} {z : ℂ}

theorem real_hasse_value (w : ℕ → ℝ) (n j : ℕ) (z : ℂ) :
    aeval z (hasseDeriv j (wordPoly ℝ n w)) =
      ∑ i ∈ range n, (i.choose j : ℂ) * (w i : ℂ) * z^(i-j) := by
  simp only [wordPoly,map_sum,C_mul_X_pow_eq_monomial,
    hasseDeriv_monomial,aeval_monomial,map_mul,map_natCast]
  rfl

theorem real_hasse_le (hw : W.natDegree < n) (hb : ∀ i < n, |W.coeff i| ≤ c)
    (hc : c ≤ 1) (hz : ‖z‖ = 1) (j : ℕ) :
    ‖aeval z (hasseDeriv j W)‖ ≤ (n.choose (j+1) : ℝ) := by
  conv_lhs => rw [← F167.on_sites hw]
  rw [real_hasse_value,← sum_choices,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    norm_pow,hz,one_pow,mul_one]
  exact mul_le_of_le_one_right (by positivity) ((hb i (mem_range.mp hi)).trans hc)

theorem real_cyclo_dvd (hd : 0 < d) (W : ℝ[X]) :
    cyclotomic d ℝ ^ j ∣ W ↔
      ∀ z : ℂ, IsPrimitiveRoot z d → ∀ i < j, aeval z (hasseDeriv i W) = 0 := by
  rw [← Polynomial.map_dvd_map (algebraMap ℝ ℂ) Complex.ofReal_injective
    ((cyclotomic.monic d ℝ).pow j),Polynomial.map_pow,map_cyclotomic,cyclo_complex_dvd hd]
  simp_rw [hasse_map, eval_map, aeval_def]

theorem same_hasse (hd : 0 < d) (hz : IsPrimitiveRoot z d)
    (he : cyclotomic d ℝ ^ j ∣ W - H.map toReal) {i : ℕ} (hi : i < j) :
    aeval z (hasseDeriv i W) = aeval z (hasseDeriv i H) := by
  have ht := (real_cyclo_dvd hd _).mp he z hz i hi
  rw [map_sub,map_sub,hasse_map,sub_eq_zero] at ht
  exact ht.trans (aeval_map_algebraMap ℝ z _)

theorem Common.jet (hc : Common n k H W c) (hr : Range n k)
    (hd : 0 < d) (hz : IsPrimitiveRoot z d) (hj : j < copies n k d) :
    aeval z (hasseDeriv j W) = aeval z (hasseDeriv j H) := by
  have hu := Polynomial.map_dvd toReal (hr.row_dvd hd)
  rw [Polynomial.map_pow,map_cyclotomic] at hu
  exact same_hasse hd hz (hu.trans hc.agree) hj

theorem force_row (hk : k ≤ n) (hd : IsPrimePow d) (ho : (X-1)^k ∣ H)
    (hh : ∀ z : ℂ, IsPrimitiveRoot z d → ∀ j < b n k d,
      ‖aeval z (hasseDeriv j H)‖ ≤ (n.choose (j+1):ℝ)) :
    cyclotomic d ℤ ^ b n k d ∣ H := by
  obtain ⟨Q,hQ⟩ := ho
  have h : ∀ r < b n k d, cyclotomic d ℤ ∣ hasseDeriv r Q := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      by_contra hb
      obtain ⟨z,hz,hbound⟩ := large_conjugate hd k hb
      have low : ∀ i < r, aeval z (hasseDeriv i Q) = 0 := fun i hi =>
        (cyclo_dvd_iff hd.pos hz _).mp (ih i hi (hi.trans hr))
      have ht := (hh z hz r hr).trans_lt ((Nat.choose_le_pow_div _ _).trans_lt
        (below_b hk (Nat.succ_pos r) hr))
      rw [hQ,hasse_mul_flat z _ _ low,_root_.map_pow,_root_.map_sub,
        aeval_X,map_one] at ht
      exact (not_lt_of_ge hbound) ht
  rw [hQ]
  exact dvd_mul_of_dvd_right ((cyclo_dvd_pow hd.pos Q).mpr
    fun _ hz r hr => (cyclo_dvd_iff hd.pos hz _).mp (h r hr)) _

end
end XII
