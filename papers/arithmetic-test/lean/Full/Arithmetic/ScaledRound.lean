import Arithmetic.NearestDFT

/-! The half-target version of the primitive Fourier interpolation.
Doubling the integral change before symmetrizing keeps the parity class. -/
namespace Arithmetic
open Finset Polynomial
noncomputable section

variable {d c : ℕ} {P : ℤ[X]}

theorem fourier_half_change (hd : 0 < d) (h : ScalarIn (cyclotomic d ℤ) P c) (hc : 0 < c)
    (A : ℝ[X]) :
    ∃ R : ℤ[X], R.natDegree < d.totient ∧
      ∀ z, IsPrimitiveRoot z d →
        ‖aeval z (4*P*R) - eval z (A.map rC)‖ ≤ 2*(c:ℝ)*d := by
  let B := C ((1:ℝ)/2) * A
  obtain ⟨R,hR,he⟩ := preimage_round hd h hc B
  refine ⟨R,hR,fun z hz => ?_⟩
  have hh : aeval z (4*P*R) - eval z (A.map rC) =
      2 * (aeval z (2*P*R) - eval z (B.map rC)) := by
    rw [show B = C ((1:ℝ)/2) * A from rfl,Polynomial.map_mul,map_C,eval_mul,eval_C]
    simp only [map_mul,map_ofNat,rC,Complex.ofRealHom_eq_coe,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [hh,norm_mul,Complex.norm_ofNat,mul_assoc (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (he z hz) (by norm_num)

end
end Arithmetic
