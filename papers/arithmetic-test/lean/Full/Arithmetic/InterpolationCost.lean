import Arithmetic.GramInterpolation

/-! The inverse Gram correction is uniformly o(Δ) before averaging. -/
namespace Arithmetic.Legendre
open Polynomial Finset Filter
open scoped ComplexConjugate Classical
noncomputable section

def size (m : ℕ) (a : ℝ) := Real.exp (a*scale m + (1/4)*width m)

variable {m n k : ℕ} {a η : ℝ}

theorem size_one (hm : Regular m) (ha : Allowed m a) : 1 ≤ size m a := by
  have he := (eps_pos hm.ge).trans_le ha.1
  have hs := scale_pos (by have := hm.ge; omega : 0 < m)
  have := width_pos hm.ge
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem cost_small (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n, InBlock m n → ∀ a,
      336 * (m:ℝ)^10 * (size m a / n) ≤ η * delta m a := by
  filter_upwards [poly_le_width 11 (by norm_num : (0:ℝ) < 3/4),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (336/η))] with m he ht
  intro n hn a
  have hn0 := hn.pos
  have hx : 336*(m:ℝ)^10 ≤ η * Real.exp (3/4 * width m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hη.le)
    rw [div_le_iff₀ hη] at ht
    linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 10)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hs : 0 < size m a := Real.exp_pos _
  calc _
      ≤ η * Real.exp (3/4 * width m) * size m a := mul_le_mul_of_nonneg_right hx hs.le
    _ = η * delta m a * block m := by
      rw [mul_assoc,size,← Real.exp_add,mul_assoc,mul_comm (delta _ _),delta_exp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hn.1)
      (mul_pos hη (delta_pos _ _)).le

theorem do_interpolate (hm : Regular m) (hm' : 32768 ≤ m) (hn : InBlock m n)
    (hn' : m^36 ≤ n) (ha : Allowed m a) (hk0 : 0 < k) (hk : k ≤ cap m)
    {w : ℕ → ℝ} {D G : ℤ[X]} {r : Bool}
    (hw : Realizes n (orderPoly m k) (listPoly (retained m k a)) G w)
    (hD : Lift n k r (orderPoly m k) (listPoly (retained m k a)) G D)
    (he : NearMeans m n k a (1/4*width m) D w)
    (ht : |moment n k (D.map toReal) - moment n k (wordPoly ℝ n w)| ≤ 1/n) :
    ∃ B : ℝ[X], B.natDegree < n ∧
      (strongPoly m k).map toReal ∣ wordPoly ℝ n w + B - D.map toReal ∧
      ∀ j, |B.coeff j| ≤ 336 * (m:ℝ)^10 * (size m a / n) := by
  let P := D.map toReal - wordPoly ℝ n w
  have hn0 := hn.pos
  have hs := ordinary_roster hm.room hk0 hk ha.1 (ha.2.trans (by norm_num))
  have hP : P.natDegree < n := (natDegree_sub_le _ _).trans_lt
    (max_lt (natDegree_map_le.trans_lt (hD.1.trans_lt (by omega)))
      ((word_degree _ _).trans_lt (by omega)))
  have hp : (pad m k (retained m k a)).map toReal ∣ P := by
    have hu := Polynomial.map_dvd toReal hD.2.2.1
    rw [Polynomial.map_sub] at hu
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hu hw
  have hmom : |moment n k P| ≤ size m a / n := by
    rw [moment_sub]
    exact ht.trans (div_le_div_of_nonneg_right (size_one hm ha) (by positivity))
  obtain ⟨B,hB,hb,hc⟩ := real_interpolate hm hm' hs hn' hP hp (fun d hd z hz =>
    (he d hd z hz).trans (Real.exp_le_exp.mpr
      (add_le_add_right ((Grid.new_orders hm.ge ha).mp hd).2.2.le _))) hmom
  refine ⟨B,hB,?_,hc⟩
  rwa [add_comm,← sub_sub_eq_add_sub]

end
end Arithmetic.Legendre
