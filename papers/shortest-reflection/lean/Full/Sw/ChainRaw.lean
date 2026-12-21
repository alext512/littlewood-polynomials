import Sw.ChainSpan

namespace Shortest.Frequency
open Polynomial Finset
noncomputable section

namespace Spectrum
open Symmetry

variable {L n k q d e p i j b t G D h : ℕ} {u : Seq ℂ}
  {m μ : ℕ → ℕ} {s : Finset ℕ} {z : ℂ} {P Q : ℂ[X]} {A B : ℤ[X]}

def raw (P : ℂ[X]) (k : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ P.support, P.coeff i * (i:ℂ)^k * z^i

theorem signal (P : ℂ[X]) (u : Seq ℂ) (i : ℕ) :
    aeval jump P u i = ∑ j ∈ P.support, P.coeff j * u (i+j) := by
  calc
    _ = aeval jump (∑ j ∈ P.support, C (P.coeff j)*X^j) u i := by
      simp only [C_mul_X_pow_eq_monomial,←Polynomial.sum_def,sum_monomial_eq]
    _ = _ := by
      rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,map_pow,aeval_X,aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,
        Pi.smul_apply,steps,smul_eq_mul]

theorem raw_signal (P : ℂ[X]) (b : ℕ) (z : ℂ) :
    raw P b z = aeval jump P (wave z b) 0 := by
  rw [raw,signal]
  simp only [wave,zero_add,mul_assoc]

theorem harmonic (P : ℂ[X]) (c z : ℂ) (i : ℕ) :
    aeval jump P (fun j => c*z^j) i = P.eval z * c * z^i := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add,LinearMap.add_apply,Pi.add_apply,eval_add,a,b]; ring
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,Module.End.mul_apply,
      Module.algebraMap_end_apply,Pi.smul_apply,steps,smul_eq_mul,
      eval_mul,eval_C,eval_pow,eval_X,pow_add]
    ring

end Spectrum

end
end Shortest.Frequency
