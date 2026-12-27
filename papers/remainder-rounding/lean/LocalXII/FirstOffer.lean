import LocalXII.FirstPrice
import LocalXII.FiniteE

namespace LocalXII
open Polynomial Finset F167 Arithmetic
noncomputable section

namespace Spec

variable {n k D s : ℕ}

theorem first_price (hk : 0 < k) (fit : k ≤ D)
    (long : 6*(D:ℝ)^42*Z n k ≤ n) (hs : s ∈ Icc 1 D) :
    priceAt (b n k) n D s ≤ Z n k * D^3 := by
  have hd := hk.trans_le fit
  have size := (b_size n s hk).trans fit
  have d : (1:ℝ) ≤ D := by exact_mod_cast hd
  have z := Z_one n hk
  have uz := zero_lt_one.trans z
  have bound : 6*(D:ℝ)^42 ≤ n :=
    (le_mul_of_one_le_right (by positivity) z.le).trans long
  have h : (D:ℝ) * (Z n k * D^2) = Z n k * (D:ℝ)^3 := by ring
  refine le_trans ?_ h.le
  by_cases ne : s = 1
  · subst s
    have est := cross_flat (m:=b n k) (c:=8*k) hs (fun t _ => by
      simpa using weight_bound n t hk)
    have pay : 6*(D:ℝ)^2*D^40 ≤ n := by
      convert bound using 1
      ring
    apply absorb hs size (by positivity) (by positivity) pay
    rw [b_one,← pow_mul]
    refine est.trans ?_
    rw [show 5*(8*k)+1 = 1+40*k by omega,pow_add,pow_one]
    gcongr
    have w : (D:ℝ) ≤ (D:ℝ)^2 := by nlinarith
    exact w.trans (le_mul_of_one_le_left (by positivity) z.le)
  by_cases pp : IsPrimePow s
  · have pay : 6*(D:ℝ)^2*(Z n k*D) ≤ n := by
      rw [show 6*(D:ℝ)^2*(Z n k*D) = 6*(D:ℝ)^3*Z n k by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ d (by decide : 3 ≤ 42)) (by norm_num : (0:ℝ) ≤ 6)) uz.le).trans long
    exact absorb hs size (by positivity) (by positivity) pay (cost_prime hs pp n hk)
  · apply pay_zero hs (b_non ne pp)
    exact (cost_other hs pp ne n hk).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) uz.le)

theorem first_offer (hk : 0 < k) (long : 6*(D₀ k:ℝ)^42*Z n k ≤ n) :
    Offer (b n k) (heavy (K k)) (D₀ k) n (Z n k * (D₀ k:ℝ)^3) := by
  have fit := (k_lt hk).le.trans (K_le_D₀ hk)
  exact ⟨one_le_mul_of_one_le_of_one_le (Z_one n hk).le
    (one_le_pow₀ (by exact_mod_cast hk.trans_le fit)),
    fun _ hs _ => first_price hk fit long hs⟩

end Spec

end
end LocalXII
