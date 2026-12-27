import XII.CheckA
import XII.CheckB
import XII.Opening
import XII.IntegerResult
import XII.Sharp

/-! Part A–B interface. Opposite reflection notation, ordinary real moments, every retained derivative, and little-o slack. -/
namespace XII
open Finset Filter Polynomial Arithmetic
open scoped Classical Topology
noncomputable section

variable {P Q n k d r b j : ℕ} {γ τ c : ℝ} {D G H : ℤ[X]} {W : ℝ[X]} {z : ℂ}

theorem reflection_orientation {S : Type} [Mul S] (n : ℕ) (f : ℕ → S) (s : S) :
    (∀ i < n, f (n-1-i) = s * f i) ↔ ∀ i < n, f i = s * f (n-1-i) := by
  constructor <;> intro h i hi <;>
    simpa only [show n-1-(n-1-i) = i by omega] using h (n-1-i) (by omega)

theorem Common.moments (h : Common n k H W c) (hk : 0 < k) (hn : k < n)
    (hj : j < k) : ∑ i ∈ range n, W.coeff i * (i:ℝ)^j = 0 := by
  have hw := Polynomial.map_dvd (algebraMap ℝ ℂ) (h.lower_all hk hn)
  rw [Polynomial.map_pow,Polynomial.map_sub,map_X,Polynomial.map_one,← C_1] at hw
  have hh := (pair_dvd one_ne_zero k _).mp hw j hj
  rw [← F167.on_sites h.gradeR,word_map,pair_word] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_zero,one_pow,mul_one,Complex.coe_algebraMap] using hh

theorem Separation.kept (h : Separation n k Q r τ D G H)
    (hd : 0 < d) (hne : d ≠ Q) (hc : cyclotomic d ℤ^b ∣ D)
    (hz : IsPrimitiveRoot z d) (hj : j < b) :
    aeval z (hasseDeriv j H) = aeval z (hasseDeriv j G) := by
  have he := modByMonic_add_div D ((cyclotomic.monic Q ℤ).pow 2)
  have hu := (pow_dvd_pow (cyclotomic Q ℤ) (by omega : 2 ≤ r+2)).trans h.multiplicity
  rw [(modByMonic_eq_zero_iff_dvd ((cyclotomic.monic Q ℤ).pow 2)).mpr hu,zero_add] at he
  refine int_jet_congr hd hz (dvd_trans ?_ h.unchanged) hj
  rw [← Polynomial.map_dvd_map toC (Int.cast_injective (α:=ℂ))
    ((cyclotomic.monic d ℤ).pow b),Polynomial.map_pow,map_cyclotomic]
  have hx := Polynomial.map_dvd toC (hc.trans (dvd_of_eq he.symm))
  rw [Polynomial.map_pow,map_cyclotomic,Polynomial.map_mul,Polynomial.map_pow,map_cyclotomic] at hx
  exact (Frame.distinct hne).pow.dvd_of_dvd_mul_left hx

theorem Family.margin_limit (h : Family P Q) (hg : 0 < γ) (R : ℝ[X][X]) :
    Tendsto (fun r => (evalTwo R (demand Q r) (Real.log (sites P Q r)) / sites P Q r) /
      tolerance (sites P Q r) r γ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.every_polynomial hg (C (C ε⁻¹) * R)] with r hh
  have hp := sites_pos P Q r
  have ht : 0 < tolerance (sites P Q r) r γ := by unfold tolerance; positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht,div_lt_iff₀ ht,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < sites P Q r)]
  rw [evalTwo,eval_mul,eval_C,eval_mul,eval_C,abs_mul,abs_inv,abs_of_pos he,
    mul_div_assoc,inv_mul_lt_iff₀ he] at hh
  exact hh

end
end XII
