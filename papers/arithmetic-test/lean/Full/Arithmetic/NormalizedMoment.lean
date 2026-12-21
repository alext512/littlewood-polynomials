import Arithmetic.MomentDerivative
import Arithmetic.MomentData
import Arithmetic.LegendreNorm

/-! Translate the power moments to normalized Legendre moments at
the actual nodes j/n, including the first moment not forced to vanish. -/
namespace Arithmetic.Legendre
open Polynomial Finset
noncomputable section

variable {k n r : ℕ} {P Q : ℝ[X]}

def powerMoment (n k : ℕ) (P : ℝ[X]) :=
  ∑ j ∈ range n, P.coeff j * (j:ℝ)^k

def moment (n k : ℕ) (P : ℝ[X]) :=
  (∑ j ∈ range n, P.coeff j * eval ((j:ℝ)/n) (L k)) / n

theorem power_pair (hP : P.natDegree < n) (r : ℕ) :
    (powerMoment n r P:ℂ) = pair (P.map rC) 1 r := by
  have he := pair_realWord P.coeff n 1 r
  rw [word_of_coeff (by omega) (by omega)] at he
  rw [he,powerMoment]
  simp

theorem low_power (hP : P.natDegree < n) (hd : (X-1)^k ∣ P) (hr : r < k) :
    powerMoment n r P = 0 := by
  apply Complex.ofReal_injective
  rw [power_pair hP,Complex.ofReal_zero]
  apply (pair_dvd one_ne_zero k _).mp _ r hr
  have he := Polynomial.map_dvd rC hd
  rwa [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one,← C_1] at he

theorem power_top (hP : P.natDegree < n) (he : P = (X-1)^k * Q) :
    powerMoment n k P = (k.factorial:ℝ) * eval 1 Q := by
  apply Complex.ofReal_injective
  rw [power_pair hP,he,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,
    Polynomial.map_one,top_pair,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  simpa only [eval_map,map_one] using (eval₂_at_apply (p := Q) rC 1)

theorem moment_expand (n k : ℕ) (P : ℝ[X]) :
    moment n k P = (∑ i ∈ range (k+1), (L k).coeff i * powerMoment n i P / (n:ℝ)^i) / n := by
  rw [moment]
  congr 1
  simp only [eval_eq_sum_range,L_degree,mul_sum,powerMoment,sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [div_pow]; ring

theorem moment_top (hP : P.natDegree < n) (hd : (X-1)^k ∣ P) :
    moment n k P = (L k).coeff k * powerMoment n k P / (n:ℝ)^(k+1) := by
  rw [moment_expand,Finset.sum_range_succ,sum_eq_zero]
  · rw [zero_add,div_div,pow_succ]
  · intro j hj
    rw [low_power hP hd (mem_range.mp hj),mul_zero,zero_div]

theorem moment_sub (n k : ℕ) (P Q : ℝ[X]) :
    moment n k (P-Q) = moment n k P - moment n k Q := by
  simp only [moment,coeff_sub,sub_mul,sum_sub_distrib,sub_div]

theorem power_add (n k : ℕ) (P Q : ℝ[X]) :
    powerMoment n k (P+Q) = powerMoment n k P + powerMoment n k Q := by
  simp only [powerMoment,coeff_add,add_mul,sum_add_distrib]

theorem power_sub (n k : ℕ) (P Q : ℝ[X]) :
    powerMoment n k (P-Q) = powerMoment n k P - powerMoment n k Q := by
  simp only [powerMoment,coeff_sub,sub_mul,sum_sub_distrib]

theorem moment_adjust (hP : P.natDegree < n) (hQ : Q.natDegree < n)
    (hp : (X-1)^k ∣ P) (hq : (X-1)^k ∣ Q) :
    moment n k P - moment n k Q =
      (L k).coeff k * (powerMoment n k P - powerMoment n k Q) / (n:ℝ)^(k+1) := by
  rw [← moment_sub,moment_top ((natDegree_sub_le _ _).trans_lt (max_lt hP hQ)) (dvd_sub hp hq),
    power_sub]

theorem power_nonzero (hP : P.natDegree < n) (hd : (X-1)^k ∣ P)
    (he : ¬(X-1)^(k+1) ∣ P) : powerMoment n k P ≠ 0 := by
  obtain ⟨Q,hQ⟩ := hd
  rw [power_top hP hQ]
  have h : eval 1 Q ≠ 0 := by
    intro hz
    have hh : X-1 ∣ Q := by rw [← C_1]; exact dvd_iff_isRoot.mpr hz
    exact he (by rw [pow_succ,hQ]; exact mul_dvd_mul_left _ hh)
  exact mul_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne') h

theorem power_congr (hP : P.natDegree < n) (hQ : Q.natDegree < n)
    (hd : (X-1)^(k+1) ∣ P-Q) : powerMoment n k P = powerMoment n k Q := by
  rw [← sub_eq_zero,← power_sub]
  exact low_power ((natDegree_sub_le _ _).trans_lt (max_lt hP hQ)) hd (by omega)

end
end Arithmetic.Legendre
